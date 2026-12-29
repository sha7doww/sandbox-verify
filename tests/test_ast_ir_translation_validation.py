"""Finite translation checks on synthetic, in-memory filesystem policies."""

from dataclasses import replace
import json

import pytest

from sandbox_verify.extractors import ast_types as ast, parse_bwrap_argv, parse_sbpl
from sandbox_verify.ir import (
    AccessRequest, FcntlCommandFilter, LiteralFilter, RegexFilter, RequireAny, SBPLRule,
)
from sandbox_verify.ir import lowering
from sandbox_verify.ir.lowering import (
    LoweringResult, TranslationProbe, TranslationValidationReport, UnsupportedConstruct,
    lower_bwrap_validated, lower_landlock_validated, lower_sbpl_validated,
    lower_unified_validated, validate_bwrap_lowering, validate_landlock_lowering,
    validate_sbpl_lowering,
)

Fs = ast.AccessFs


def _complete(result):
    assert result.status == "COMPLETE", result.unsupported_constructs or result.validation
    assert not result.unsupported_constructs
    assert result.unified_ir.backend == result.backend
    assert result.unified_ir.profile is result.ir_profile
    report = result.validation
    assert report.equivalent and not report.mismatches
    assert report.probe_count == report.matched_count > 0
    return result.ir_profile


def _unsupported(result):
    assert result.status in ("PARTIAL_UNKNOWN", "REJECTED")
    assert result.unified_ir is None and result.validation is None
    assert result.unsupported_constructs
    for item in result.unsupported_constructs:
        assert isinstance(item, UnsupportedConstruct)
        assert item.backend == result.backend
        assert item.location and item.kind and item.raw and item.reason
    return {item.kind for item in result.unsupported_constructs}


def _mismatch(report, path, op, source, target):
    assert not report.equivalent
    assert report.probe_count - report.matched_count == len(report.mismatches) > 0
    assert TranslationProbe(path, op, source, target, False) in report.mismatches


def test_sbpl_operation_families_order_and_source_mapping():
    parsed = parse_sbpl('''(version 1)
        (deny default)
        (allow file* (subpath "/tree"))
        (deny file-read* file-write* (subpath "/tree/item"))
        (allow file-read-metadata file-write-mode (literal "/tree/item"))''')
    result = lower_sbpl_validated(parsed)
    profile = _complete(result)
    assert result.provenance["source_ids"][-4:] == ["rules[2]"] * 2 + ["rules[3]"] * 2
    for op in ("file-read-data", "file-write-unlink", "file-write-data", "file-write-create"):
        assert profile.permits(AccessRequest("/tree", op))
        assert not profile.permits(AccessRequest("/tree/item", op))
    for op in ("file-read-metadata", "file-write-mode"):
        assert profile.permits(AccessRequest("/tree/item", op))
        assert not profile.permits(AccessRequest("/tree/item/child", op))


def test_sbpl_boolean_structure_and_vnode_kinds():
    parsed = parse_sbpl('''(deny default)
        (allow file-read* (require-all
            (require-any (subpath "/data") (path "/single"))
            (require-not (literal "/data/item"))
            (vnode-type DIRECTORY)))''')
    profile = _complete(lower_sbpl_validated(parsed))
    for path in ("/data", "/data/other", "/single"):
        assert profile.permits(AccessRequest(path, "file-read-data", "DIRECTORY"))
        assert not profile.permits(AccessRequest(path, "file-read-data", "REGULAR-FILE"))
    for path in ("/single/child", "/data/item", "/outside"):
        assert not profile.permits(AccessRequest(path, "file-read-data", "DIRECTORY"))


def test_sbpl_disjunction_of_filters_and_operands():
    parsed = parse_sbpl('(allow file-read* (literal "/a" "/b") (subpath "/c"))')
    profile = _complete(lower_sbpl_validated(parsed))
    assert isinstance(profile.rules[-1].filter, RequireAny)
    for path in ("/a", "/b", "/c/nested"):
        assert profile.permits(AccessRequest(path, "file-read-data"))
    assert not profile.permits(AccessRequest("/b/nested", "file-read-data"))


def test_sbpl_resolved_parameter_and_reporting_modifiers():
    parsed = parse_sbpl('''(deny default (with no-report))
        (allow file-write* (subpath (param "ROOT")) (with message "ok"))''',
                        params={"ROOT": "/Work"})
    snapshot = parsed.to_dict()
    profile = _complete(lower_sbpl_validated(parsed))
    assert parsed.to_dict() == snapshot
    assert profile.permits(AccessRequest("/Work/item", "file-write-data"))
    assert not profile.permits(AccessRequest("/Work2", "file-write-data"))


@pytest.mark.parametrize("canonical", [True, False])
def test_sbpl_canonical_node_case_and_known_ancestor(canonical):
    parsed = parse_sbpl('(allow file-read* (literal "/Work/Item") (subpath "/Work/Src"))')
    profile = _complete(lower_sbpl_validated(parsed, canonical_case=canonical))
    for path in ("/work/ITEM", "/WORK/src/File"):
        assert profile.permits(AccessRequest(path, "file-read-data")) is canonical
    assert profile.permits(AccessRequest("/Work/Item", "file-read-data"))


@pytest.mark.parametrize("count", [1, 2, 4])
def test_sbpl_raw_regex_backslashes_are_not_repaired_by_translation(count):
    pattern = "^/tree/" + "\\" * count + ".cfg$"
    parsed = parse_sbpl(f'(allow file-read-data (regex #"{pattern}"))')
    other = "/tree/" + "\\" * (count // 2) + "Xcfg"
    profile = _complete(lower_sbpl_validated(parsed, probe_paths=["/tree/.cfg", other]))
    assert profile.rules[-1].filter == RegexFilter(pattern)
    assert profile.permits(AccessRequest("/tree/.cfg", "file-read-data")) is (count == 1)
    assert profile.permits(AccessRequest(other, "file-read-data")) is (count > 1)


def test_sbpl_fcntl_baseline_is_separate_from_file_operations():
    parsed = parse_sbpl("(deny default)(deny file*)")
    profile = _complete(lower_sbpl_validated(parsed))
    for cmd in (80, 110):
        assert profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=cmd))
    assert not profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=3))


def test_sbpl_fcntl_multiple_commands_and_explicit_override():
    parsed = parse_sbpl("(allow default)(deny system-fcntl (fcntl-command 80 110 42))")
    profile = _complete(lower_sbpl_validated(parsed))
    assert profile.rules[-1].filter == FcntlCommandFilter((80, 110, 42))
    for cmd in (80, 110, 42):
        assert not profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=cmd))
    assert profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=3))


def test_sbpl_unresolved_parameter():
    result = lower_sbpl_validated(parse_sbpl('(deny file-write* (subpath (param "X")))'))
    assert "param" in _unsupported(result)
    assert "X" in result.unsupported_constructs[0].raw


def test_sbpl_condition_and_opaque_forms():
    parsed = parse_sbpl('''(import "base.sb")
        (define option #t)
        (if (defined? option) (allow file-read* (literal "/work")))''')
    assert {"if", "import", "extra_form"} <= _unsupported(lower_sbpl_validated(parsed))


def test_sbpl_all_nested_unsupported_predicates_reported_without_weakening_rule():
    parsed = parse_sbpl('''(allow file-read* (require-all
        (subpath "/work") (extension "tag")
        (require-any (sysctl-name "item") (xpc-service-name-prefix "name"))))''')
    result = lower_sbpl_validated(parsed)
    assert _unsupported(result) == {"extension", "sysctl-name", "xpc-service-name-prefix"}
    assert len({u.location for u in result.unsupported_constructs}) == 3
    assert not result.ir_profile.permits(AccessRequest("/work", "file-read-data"))


def test_sbpl_unknown_operation_and_modifier_are_both_reported():
    parsed = ast.ParsedSBPLProfile(rules=[ast.SBPLRule(
        "allow", ["file*", "other-operation"], modifiers=[ast.SBPLModifier("other-modifier")],
    )])
    result = lower_sbpl_validated(parsed)
    assert _unsupported(result) == {"operation", "other-modifier"}


@pytest.mark.parametrize("predicate", [
    ast.SBPLFilter("literal", "relative"),
    ast.SBPLFilter("require-not", children=[ast.SBPLFilter("path", "/a")] * 2),
    ast.SBPLFilter("regex", values=["^/x", "["]),
    ast.SBPLFilter("vnode-type", "OTHER"),
    ast.SBPLFilter("fcntl-command", values=["80", "other"]),
    ast.SBPLFilter("literal", value="/other", param_name="X"),
])
def test_sbpl_invalid_operand_never_disappears(predicate):
    parsed = ast.ParsedSBPLProfile(params={"X": "/a"}, rules=[
        ast.SBPLRule("deny", ["file-read*"], [predicate]),
    ])
    _unsupported(lower_sbpl_validated(parsed))


def test_sbpl_mutation_detected_on_caller_probe_and_report_roundtrip():
    parsed = parse_sbpl("(allow default)")
    profile = _complete(lower_sbpl_validated(parsed))
    changed = profile.with_rules([SBPLRule("deny", "file-read*", LiteralFilter("/custom"))])
    report = validate_sbpl_lowering(parsed, changed, probe_paths=iter(["/custom"]))
    _mismatch(report, "/custom", "file-read-data", "allow", "deny")
    assert TranslationValidationReport.from_json(report.to_json()) == report
    assert report.to_dict() == json.loads(report.to_json())


def test_sbpl_generated_probe_neighborhood_and_command_counterexamples():
    parsed = parse_sbpl('(allow default)(allow file* (literal "/Dir/Name"))')
    profile = _complete(lower_sbpl_validated(parsed))
    changed = profile.with_rules([SBPLRule("deny", "default")])
    report = validate_sbpl_lowering(parsed, changed)
    assert {"/Dir", "/Dir/Name", "/Dir/Name/child", "/Dir/Name-sibling",
            "/dIR/nAME", "/__absent__"} <= {p.path for p in report.mismatches}
    for cmd in (80, 110):
        _mismatch(report, "/Dir", f"system-fcntl({cmd})", "allow", "deny")


def test_mismatch_rejects_the_translation(monkeypatch):
    parsed = parse_sbpl('(allow file-read-data (literal "/item"))')
    monkeypatch.setattr(lowering, "LiteralFilter", lambda _: LiteralFilter("/elsewhere"))
    result = lower_sbpl_validated(parsed)
    assert result.status == "REJECTED" and result.unified_ir is None
    _mismatch(result.validation, "/item", "file-read-data", "allow", "deny")
    assert LoweringResult.from_json(result.to_json()) == result


def _mounts(*args):
    return parse_bwrap_argv(["bwrap", *args, "--", "run"])


def test_bwrap_ordered_mount_kinds_and_sources():
    parsed = _mounts(
        "--ro-bind", "/tree", "/work", "--bind", "/data", "/work/data",
        "--dev-bind", "/devices", "/devices", "--ro-bind-try", "/a", "/a",
        "--bind-try", "/b", "/b", "--tmpfs", "/temp", "--remount-ro", "/temp",
        "--symlink", "../item", "/work/link", "--dev", "/dev", "--dir", "/empty",
        "--proc", "/proc",
    )
    snapshot = parsed.to_dict()
    result = lower_bwrap_validated(parsed)
    profile = _complete(result)
    assert parsed.to_dict() == snapshot
    assert [m.kind for m in profile.mounts] == [
        "ro-bind", "bind", "dev-bind", "ro-bind-try", "bind-try", "tmpfs",
        "remount-ro", "symlink", "dev", "dir", "proc",
    ]
    assert [(m.dest, m.symlink_target or m.source) for m in profile.mounts] == [
        (m.dest, m.src) for m in parsed.mounts
    ]
    assert profile.permits("/work/data/item", "write")
    assert not profile.permits("/work/other", "write")
    assert profile.permits("/proc", "read")
    assert not profile.permits("/temp/file", "write")


def test_bwrap_later_parent_shadows_child_and_mutation_is_detected():
    parsed = _mounts("--ro-bind", "/a", "/work/sub", "--bind", "/b", "/work")
    profile = _complete(lower_bwrap_validated(parsed))
    assert profile.permits("/work/sub", "write")
    changed = replace(profile, mounts=profile.mounts[::-1])
    report = validate_bwrap_lowering(parsed, changed)
    _mismatch(report, "/work/sub", "write", "allow", "deny")
    _mismatch(report, "/work/sub", "unlink", "allow", "deny")


def test_bwrap_remount_reflags_parent_but_preserves_nested_mount():
    parsed = _mounts("--tmpfs", "/work", "--bind", "/data", "/work/sub",
                     "--remount-ro", "/work")
    profile = _complete(lower_bwrap_validated(parsed))
    assert not profile.permits("/work/item", "create")
    assert profile.permits("/work/sub/item", "create")
    assert not profile.permits("/work/sub", "unlink")


def test_bwrap_try_uses_setup_source_existence_and_keeps_skipped_action():
    parsed = _mounts("--tmpfs", "/work", "--ro-bind-try", "/object", "/work/item",
                     "--bind-try", "/missing", "/work/other")
    present = _complete(lower_bwrap_validated(parsed, setup_existing_paths={"/object"}))
    absent = _complete(lower_bwrap_validated(parsed, setup_existing_paths={"/work/item"}))
    assert len(present.mounts) == len(absent.mounts) == 3
    assert absent.mounts[1].skipped_at_setup and present.mounts[2].skipped_at_setup
    assert absent.permits("/work/item", "write")
    assert not present.permits("/work/item", "write")
    report = validate_bwrap_lowering(parsed, absent, setup_existing_paths={"/object"})
    _mismatch(report, "/work/item", "write", "deny", "allow")


def test_bwrap_required_missing_bind_is_an_abort():
    parsed = _mounts("--bind", "/source", "/work")
    result = lower_bwrap_validated(parsed, setup_existing_paths=set())
    assert "--bind" in _unsupported(result)
    assert result.status == "REJECTED"
    profile = _complete(lower_bwrap_validated(parsed))
    report = validate_bwrap_lowering(parsed, profile, setup_existing_paths=set())
    _mismatch(report, "/work", "read", "abort", "allow")


def test_bwrap_unknown_flags_and_indirect_arguments():
    parsed = ast.ParsedBwrapProfile(flags=ast.BwrapFlags(
        extra_flags=[("--other", ["x"])], args_fds=["7"],
    ))
    parsed.unknown_flags = ["--unknown"]
    assert _unsupported(lower_bwrap_validated(parsed)) == {"--unknown", "--other", "--args"}


@pytest.mark.parametrize("op", ["--bind-data", "--ro-bind-data", "--file", "--mqueue",
                                "--bind-fd", "--ro-bind-fd"])
def test_bwrap_unsupported_mount_is_diagnosed(op):
    parsed = ast.ParsedBwrapProfile(mounts=[
        ast.BwrapMountOp("--tmpfs", "/tree"), ast.BwrapMountOp(op, "/tree/slot", "3"),
    ])
    result = lower_bwrap_validated(parsed)
    assert _unsupported(result) == {op}
    assert result.unsupported_constructs[0].location == "mounts[1]"
    assert len(result.ir_profile.mounts) == 1


def test_bwrap_restrictions_are_not_erased():
    parsed = _mounts("--perms", "555", "--size", "4096", "--tmpfs", "/data")
    assert _unsupported(lower_bwrap_validated(parsed)) == {"--perms", "--size"}


def test_bwrap_unknown_source_and_destination_reported():
    parsed = ast.ParsedBwrapProfile(mounts=[
        ast.BwrapMountOp("--bind", "/tree"), ast.BwrapMountOp("--dir", "relative"),
    ])
    result = lower_bwrap_validated(parsed)
    assert _unsupported(result) == {"--bind", "--dir"}


def _rule(path, mask, **kwargs):
    return ast.LandlockRule(path, path, int(mask), mask.flag_names(), "read_write", **kwargs)


def _layer(*rules, abi=5, handled=None, **kwargs):
    if handled is None:
        handled = Fs.from_all(abi)
    return ast.ExtractedLandlockProfile(
        abi, "best_effort", handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(), rules=list(rules), **kwargs,
    )


@pytest.mark.parametrize("abi", range(1, 6))
def test_landlock_abi_and_handled_rights(abi):
    layer = _layer(_rule("/data", Fs.from_all(abi)), abi=abi)
    profile = _complete(lower_landlock_validated(layer))
    assert profile.abi_version == abi
    assert profile.handled_access_fs == int(Fs.from_all(abi))
    assert profile.permits("/data/item", Fs.READ_FILE)
    assert not profile.permits("/other", Fs.READ_FILE)
    assert profile.permits("/other", Fs.TRUNCATE) is (abi < 3)
    assert profile.permits("/other", Fs.IOCTL_DEV) is (abi < 5)
    assert profile.permits("/data", Fs.REFER) is (abi >= 2)


def test_landlock_additive_parent_and_repeated_child_grants():
    layer = _layer(_rule("/data", Fs.READ_FILE), _rule("/data/sub", Fs.WRITE_FILE),
                   _rule("/data/sub", Fs.EXECUTE))
    profile = _complete(lower_landlock_validated(layer))
    assert len(profile.rules) == 3
    assert profile.effective_mask("/data/sub/item") == Fs.READ_FILE | Fs.WRITE_FILE | Fs.EXECUTE
    assert profile.effective_mask("/data/sub2") == Fs.READ_FILE
    changed = replace(profile, rules=profile.rules[1:])
    report = validate_landlock_lowering(layer, changed)
    _mismatch(report, "/data/sub", "READ_FILE", "allow", "deny")
    _mismatch(report, "/data/sub", "effective_mask", "0x7", "0x3")


def test_landlock_resolved_path_and_skipped_paths_preserved():
    rule = replace(_rule("/alias", Fs.READ_FILE), resolved_path="/object",
                   followed_symlinks=["/alias"])
    absent = _rule("/absent", Fs.WRITE_FILE)
    absent.exists_at_setup = False
    skipped = ast.LandlockSkippedPath("/missing", "read_only", "absent")
    layer = _layer(rule, absent, skipped_paths=[skipped])
    result = lower_landlock_validated(layer)
    profile = _complete(result)
    assert profile.permits("/object", Fs.READ_FILE)
    assert not profile.permits("/alias", Fs.READ_FILE)
    assert [r.path for r in profile.dropped_rules()] == ["/absent", "/missing"]
    assert not profile.permits("/absent", Fs.WRITE_FILE)
    assert result.provenance["skipped_paths"] == [skipped.to_dict()]
    assert result.provenance["rules"][0]["configured_path"] == "/alias"


def test_landlock_refer_both_parents_and_no_gain():
    layer = _layer(_rule("/tree", Fs.REFER), _rule("/tree/sub", Fs.WRITE_FILE))
    profile = _complete(lower_landlock_validated(layer))
    assert not profile.refer_rename_allowed("/tree", "/tree/sub")[0]
    assert profile.refer_rename_allowed("/tree/sub", "/tree")[0]
    assert not profile.refer_rename_allowed("/tree", "/other")[0]
    changed = replace(profile, handled_access_fs=int(Fs.REFER))
    report = validate_landlock_lowering(layer, changed)
    _mismatch(report, "/tree", "REFER->/tree/sub", "deny", "allow")


def test_landlock_unhandled_refer_and_unrestricted_ordinary_rights():
    layer = _layer(handled=Fs.READ_FILE)
    profile = _complete(lower_landlock_validated(layer))
    assert profile.permits("/item", Fs.WRITE_FILE)
    assert not profile.permits("/item", Fs.REFER)
    assert not profile.refer_rename_allowed("/a", "/b")[0]


@pytest.mark.parametrize("explicit", [False, True])
def test_landlock_no_applied_ruleset_is_distinct_from_enforced_empty_layer(explicit):
    layer = _layer(enforced=explicit)
    if explicit:
        layer.ruleset_applied = False
    result = lower_landlock_validated(layer)
    profile = _complete(result)
    assert result.provenance["ruleset_applied"] is False
    assert profile.handled_access_fs == 0 and profile.rules == ()
    assert profile.permits("/item", Fs.WRITE_FILE | Fs.REFER)
    assert profile.refer_rename_allowed("/a", "/b")[0]
    enforced = _complete(lower_landlock_validated(_layer()))
    assert not enforced.permits("/item", Fs.WRITE_FILE | Fs.REFER)


@pytest.mark.parametrize("abi", [0, 6])
def test_landlock_out_of_range_abi_is_not_approximated(abi):
    layer = ast.ExtractedLandlockProfile(abi, "best_effort", enforced=False)
    assert "abi" in _unsupported(lower_landlock_validated(layer))


@pytest.mark.parametrize("status", ["degraded", "unavailable", "partially_enforced"])
def test_landlock_degraded_outcome_distinct_from_no_layer(status):
    layer = _layer(enforced=False)
    layer.status = status
    assert "status" in _unsupported(lower_landlock_validated(layer))


def test_landlock_failed_or_ambiguous_preparation():
    for layer in (_layer(enforced=False, fatal_error="unavailable"),
                  _layer(_rule("/item", Fs.READ_FILE), enforced=False),
                  _layer(skipped_paths=[ast.LandlockSkippedPath("/item", "read_only",
                                                               "unavailable", fatal=True)])):
        _unsupported(lower_landlock_validated(layer))


def test_landlock_unknown_rights_and_rule_kinds():
    layer = _layer(_rule("/item", Fs.IOCTL_DEV), _rule("/other", Fs.READ_FILE, rule_type="Other"),
                   abi=1, handled=Fs.READ_FILE | Fs.TRUNCATE)
    result = lower_landlock_validated(layer)
    assert _unsupported(result) == {"access_mask", "Other"}
    assert len(result.unsupported_constructs) == 3


@pytest.mark.parametrize("source", [
    parse_sbpl('(allow file* (literal "/item"))'),
    _mounts("--tmpfs", "/work", "--remount-ro", "/work"),
    _layer(_rule("/tree", Fs.READ_FILE)),
    parse_sbpl('(deny file-read* (extension "option"))'),
    ast.ExtractedLandlockProfile(0, "hard_requirement"),
])
def test_unified_dispatch_and_json_round_trip(source):
    result = lower_unified_validated(source, probe_paths=["/custom"])
    payload = json.loads(result.to_json())
    assert payload == result.to_dict()
    restored = LoweringResult.from_dict(payload)
    assert restored == result == LoweringResult.from_json(result.to_json())
    if restored.status == "COMPLETE":
        _complete(restored)
    else:
        _unsupported(restored)


def test_unified_dispatch_rejects_unknown_type():
    with pytest.raises(TypeError, match="Unsupported extractor AST"):
        lower_unified_validated(object())


@pytest.mark.parametrize(("operands", "expected"), [
    ('"/first" (param "ROOT")', ["/first", "/root"]),
    ('(param "ROOT") "/last"', ["/root", "/last"]),
    ('(param "ROOT") (param "OTHER")', ["/root", "/other"]),
])
def test_sbpl_resolved_operands_retain_order(operands, expected):
    parsed = parse_sbpl(f"(allow file-read* (literal {operands}))",
                        params={"ROOT": "/root", "OTHER": "/other"})
    profile = _complete(lower_sbpl_validated(parsed))
    assert [child.path for child in profile.rules[-1].filter.children] == expected


def test_sbpl_unbound_operand_alongside_literal():
    parsed = parse_sbpl('(allow file-read* (literal (param "UNBOUND") "/last"))')
    assert "param" in _unsupported(lower_sbpl_validated(parsed))


def test_bwrap_mount_word_round_trip_including_source_free_proc():
    args = ["--tmpfs", "/work", "--proc", "/proc", "--dev", "/dev"]
    result = lower_bwrap_validated(_mounts(*args))
    for translated in (result, LoweringResult.from_json(result.to_json())):
        profile = _complete(translated)
        assert profile.to_argv() == ["bwrap", *args]


def test_inconsistent_complete_result_cannot_be_restored():
    data = lower_sbpl_validated(parse_sbpl("(deny default)")).to_dict()
    data["validation"]["matched_count"] -= 1
    with pytest.raises(ValueError, match="validation report"):
        LoweringResult.from_dict(data)
    data["validation"] = None
    with pytest.raises(ValueError, match="COMPLETE"):
        LoweringResult.from_dict(data)


def test_landlock_indeterminate_setup_state():
    rule = _rule("/object", Fs.READ_FILE)
    rule.exists_at_setup = None
    layer = _layer(rule)
    assert "exists_at_setup" in _unsupported(lower_landlock_validated(layer))
    layer = _layer(enforced=False)
    layer.unavailable = True
    assert "status" in _unsupported(lower_landlock_validated(layer))
