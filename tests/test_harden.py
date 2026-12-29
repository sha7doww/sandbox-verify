"""Model-level regression tests for prepared plans. No sandbox is installed."""

from dataclasses import replace
import json
import os

import pytest

from sandbox_verify.extractors import (
    AccessFs,
    BwrapFlags,
    BwrapMountOp,
    ExtractedLandlockProfile,
    LandlockRule,
    LandlockSkippedPath,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLRule,
    compile_landlock_policy,
    parse_bwrap_argv,
    parse_sbpl,
)
from sandbox_verify.harden import (
    HardeningConfig,
    HardeningDiagnostic,
    ProtectedPath,
    WorkspaceOperation as Op,
    evaluate_usability,
    harden_bwrap,
    harden_landlock,
    harden_sbpl,
    operation_allowed,
    render_bwrap_argv,
    render_sbpl,
)


def _codes(result):
    return {d.code for d in result.diagnostics}


def _workspace():
    return parse_sbpl('''(version 1)
        (deny default)
        (allow file-read*)
        (allow file-write* (subpath "/work"))''')


def _mount(root):
    return parse_bwrap_argv(["bwrap", "--bind", str(root), str(root), "--", "build"])


def _rule(path, rights, target="directory", **kwargs):
    return LandlockRule(str(path), str(path), int(rights), rights.flag_names(),
                        "read_write", target_kind=target, **kwargs)


def _layer(*rules, abi=3, handled=None):
    if handled is None:
        handled = AccessFs.from_all(abi)
    return ExtractedLandlockProfile(
        abi, "best_effort", handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(), rules=list(rules),
    )


def test_json_inputs_and_results():
    cfg = json.loads(HardeningConfig().to_json())
    assert cfg.pop("block_fcntl_commands") == [80, 110]
    assert all(value is True for value in cfg.values())
    diagnostic = HardeningDiagnostic("scope", "warning", "N2", "Check scope.")
    assert json.loads(diagnostic.to_json()) == diagnostic.to_dict()
    for result in (harden_sbpl(_workspace()), harden_bwrap(_mount("/work")),
                   harden_landlock(_layer(_rule("/work", AccessFs.READ_DIR)))):
        data = json.loads(result.to_json())
        assert data["idempotent_verified"]
        assert data["hardened_profile"] == result.hardened_profile.to_dict()
        assert data["rendered_artifact"] == result.rendered_artifact


def test_sbpl_stable_strata_and_no_new_grant():
    original = parse_sbpl('''(version 1)
        (deny default (with no-report))
        (deny file-write* (subpath "/work/managed"))
        (allow file-read*)
        (allow file-write* (subpath "/work"))
        (deny file-read-data (literal "/private"))''')
    snapshot = original.to_dict()
    assert operation_allowed(original, Op("write", "/work/managed/file"))
    result = harden_sbpl(original)
    final = result.hardened_profile
    assert "H-SBPL-1" in result.transforms_applied
    assert original.to_dict() == snapshot
    assert final.rules[0].operations == ["default"]
    assert final.rules[0].modifiers[0].kind == "no-report"
    assert [r.raw for r in final.rules if r.action == "allow"] == [
        r.raw for r in original.rules if r.action == "allow"
    ]
    assert not operation_allowed(final, Op("write", "/work/managed/file"))
    assert operation_allowed(final, Op("write", "/work/managed-other/file"))
    assert not operation_allowed(final, Op("write", "/outside"))
    assert harden_sbpl(final).hardened_profile == final


@pytest.mark.parametrize("branch", ["a", "b", "c"])
def test_sbpl_braces_recursive_zero_or_many_and_directory_pins(branch):
    pattern = "/work/{a,{b,c}}/src/**/cfg/*.ini"
    result = harden_sbpl(_workspace(), protected_patterns=[pattern])
    final = result.hardened_profile
    root = f"/work/{branch}"
    for path in ("/work", root, root + "/src", root + "/src/u/v/w", root + "/src/u/cfg"):
        assert not operation_allowed(final, Op("unlink", path, is_dir=True))
    assert operation_allowed(final, Op("unlink", root + "/src/u/v/file"))
    for path in (root + "/src/cfg/a.ini", root + "/src/.a/b/c/cfg/a.ini"):
        for kind in ("write", "create", "unlink"):
            assert not operation_allowed(final, Op(kind, path))
    for path in (root + "/src/cfg/aXini", root + "/src/cfg/sub/a.ini", "/work/d/src/cfg/a.ini"):
        assert operation_allowed(final, Op("write", path))
    assert {"H-SBPL-2", "H-SBPL-3", "H-SBPL-4", "H-SBPL-5"} <= set(result.transforms_applied)
    assert result.idempotent_verified
    assert parse_sbpl(result.rendered_artifact) == final
    assert render_sbpl(final) == result.rendered_artifact
    assert harden_sbpl(final, [pattern]).rendered_artifact == result.rendered_artifact


def test_sbpl_literal_subpath_and_prospective_names():
    name = '/work/dir/x*?["z"]'
    result = harden_sbpl(_workspace(), [ProtectedPath(name), "/work/future"],
                         protected_subpaths=["/work/config"])
    final = result.hardened_profile
    for target in (name, "/work/future", "/work/config", "/work/config/one"):
        for op in ("write", "unlink", "create"):
            assert not operation_allowed(final, Op(op, target))
    assert operation_allowed(final, Op("create", "/work/configure/file"))
    assert operation_allowed(final, Op("create", "/work/future/child"))
    assert operation_allowed(final, Op("create", "/work/dir/xyz"))
    for op in ("file-write-create", "file-write-data", "file-write-unlink"):
        assert any(f.value == "/work/future"
                   for r in final.rules_for_operation(op, action="deny") for f in r.filters)


def test_sbpl_roundtrip_conditional_static_coverage_and_params():
    original = parse_sbpl(r'''(version 1)
        (import "base.sb")
        (define enabled #t)
        (deny default)
        (if enabled (allow file-read-data (subpath (param "ROOT")) (with message "ok\"!"))
                    (deny system-fcntl (fcntl-command 80 110)))
        (allow file-write* (require-all (subpath "/work") (require-not (regex #"\.bak$"))))
        (deny system-fcntl (require-not (fcntl-command 80 110)))''', params={"ROOT": "/work"})
    result = harden_sbpl(original)
    assert "(deny system-fcntl (fcntl-command 80 110))" in result.rendered_artifact.splitlines()
    final = result.hardened_profile
    assert final.has_fcntl_deny([80, 110])
    assert final.imports == original.imports and final.extra_forms == original.extra_forms
    assert final.rules[1].condition == "enabled"
    assert final.rules[1].filters[0].value == "/work"
    assert final.rules[1].modifiers == original.rules[1].modifiers
    assert parse_sbpl(result.rendered_artifact, params=original.params) == final
    assert harden_sbpl(final).hardened_profile == final


def test_sbpl_optional_passes_and_unbound_param():
    cfg = HardeningConfig(pin_glob_intermediates=False, guard_nonexistent_targets=False,
                          block_fcntl_commands=(), expand_brace_ancestors=False)
    final = harden_sbpl(_workspace(), ["/work/**/item", "/work/{a,b}/file"], config=cfg)
    assert not final.hardened_profile.rules_for_operation("system-fcntl")
    assert operation_allowed(final.hardened_profile, Op("create", "/work/item"))
    assert operation_allowed(final.hardened_profile, Op("unlink", "/work/a", is_dir=True))
    assert not operation_allowed(final.hardened_profile, Op("write", "/work/item"))
    assert harden_sbpl(parse_sbpl('(allow file-write* (subpath (param "P")))')).rejected


def test_sbpl_ast_without_source_text_and_custom_command_set():
    original = ParsedSBPLProfile(version=1, rules=[
        SBPLRule("allow", ["file-write*"], [SBPLFilter("subpath", "/work")]),
    ])
    config = HardeningConfig(block_fcntl_commands=(110, 100, 110))
    result = harden_sbpl(original, ["/work/{red,blue}/[!x]?"], config=config)
    final = result.hardened_profile
    assert "(deny system-fcntl (fcntl-command 100 110))" in result.rendered_artifact
    assert not operation_allowed(final, Op("write", "/work/blue/a2"))
    assert operation_allowed(final, Op("write", "/work/blue/x2"))
    assert operation_allowed(final, Op("write", "/work/blue/a/2"))
    assert parse_sbpl(render_sbpl(final)) == final


@pytest.mark.parametrize("pattern", ["relative", "/a/../b", "/w/b**c", "/w/{x,}", "/w/[abc"])
def test_bad_or_unanchored_selector_rejected(pattern):
    with pytest.raises(ValueError):
        harden_sbpl(_workspace(), [pattern])


def test_bwrap_order_flags_prefixes_command_and_fixed_point():
    profile = parse_bwrap_argv([
        "/bin/bwrap", "--die-with-parent", "--setenv", "A", "--bind", "--unsetenv", "A",
        "--cap-drop", "ALL", "--seccomp", "5", "--add-seccomp-fd", "6", "--uid", "0",
        "--ro-bind", "/work/config", "/work/config", "--perms", "555", "--size", "500",
        "--tmpfs", "/work/mask", "--remount-ro", "/work/mask", "--bind", "/work", "/work",
        "--ro-bind", "/a", "/a", "--bind", "/a", "/a", "--", "test", "--bind", "x",
    ])
    original = profile.to_dict()
    result = harden_bwrap(profile)
    final = result.hardened_profile
    assert profile.to_dict() == original
    assert "H-BWRAP-1" in result.transforms_applied
    assert final.flags == profile.flags and final.command == profile.command
    assert final.binary == "/bin/bwrap" and "--add-seccomp-fd" in result.rendered_artifact
    assert final.mounts_for_dest("/a")[-1].is_readonly
    tmp, seal = final.mounts_for_dest("/work/mask")
    assert tmp.size == 500 and tmp.perms == "555" and seal.op == "--remount-ro"
    assert final.mounts_for_dest("/work")[0].order < tmp.order < seal.order
    assert not operation_allowed(final, Op("write", "/work/config/a"))
    assert operation_allowed(final, Op("write", "/work/configurable/a"))
    assert parse_bwrap_argv(result.rendered_artifact) == final
    assert render_bwrap_argv(final) == result.rendered_artifact
    assert harden_bwrap(final).hardened_profile == final


def test_bwrap_no_writable_child_resurrection():
    profile = parse_bwrap_argv(["--bind", "/work/sub", "/work/sub", "--ro-bind", "/work", "/work"])
    assert not operation_allowed(profile, Op("write", "/work/sub/x"))
    result = harden_bwrap(profile)
    assert not operation_allowed(result.hardened_profile, Op("write", "/work/sub/x"))


def test_bwrap_ast_only_renderer():
    flags = BwrapFlags(unshare_pid=True, chdir="/work", uid=0, gid=1, hostname="host",
                       seccomp_fds=["3", "4"], cap_drop=["ALL"], cap_add=["CAP_X"],
                       setenv=[("NAME", "ok")], unsetenv=["OLD"],
                       extra_flags=[("--info-fd", ["5"])])
    profile = ParsedBwrapProfile(flags=flags, mounts=[BwrapMountOp("--dir", "/work")])
    assert parse_bwrap_argv(render_bwrap_argv(profile)).flags == flags
    assert harden_bwrap(profile).idempotent_verified
    assert harden_bwrap(parse_bwrap_argv(["--args", "4"])).rejected


def test_bwrap_each_mask_is_immutable_and_identity_preserved():
    profile = parse_bwrap_argv([
        "--bind", "/dev/null", "/work/a", "--bind", "/mask", "/work/b",
        "--bind-try", "/other", "/work/c", "--bind", "/work", "/work",
        "--bind-data", "6", "/work/d", "--tmpfs", "/work/e",
    ])
    options = dict(mask_paths=["/work/c", "/work/d", "/work/e"], mask_sources=["/mask"])
    result = harden_bwrap(profile, **options)
    final = result.hardened_profile
    assert "H-BWRAP-2" in _codes(result)
    for path, src in zip("abc", ["/dev/null", "/mask", "/other"]):
        m, = final.mounts_for_dest("/work/" + path)
        assert m.op == "--ro-bind" and m.src == src
    assert final.mounts_for_dest("/work/d")[0].op == "--ro-bind-data"
    assert final.mounts_for_dest("/work/e")[-1].op == "--remount-ro"
    assert [m.dest for m in final.mounts if m.op == "--bind"] == ["/work"]
    assert harden_bwrap(final, **options).hardened_profile == final


def test_bwrap_depth_complete_braces_and_empty_directories(tmp_path):
    names = ["a/b/c/d/e/protected/hooks", "sub/protected/hooks", "protected/hooks"]
    files = ["a/b/c/d/e/protected/abc1.ini", "a/b/c/hidden/test2.ini",
             "x/hidden/.cfg2.ini", "protected/a01.ini"]
    for name in names:
        (tmp_path / name).mkdir(parents=True)
    for name in files + ["a/b/c/d/e/protected/abc3.ini", "protected/ab/d1.ini"]:
        path = tmp_path / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.touch()
    patterns = ["**/{hidden,protected}/*?[12].ini", "**/protected/hooks/"]
    profile = _mount(tmp_path)
    result = harden_bwrap(profile, tree_root=tmp_path, protected_patterns=patterns)
    final = result.hardened_profile
    assert not result.rejected
    assert {m.dest for m in final.mounts if m.is_readonly} == {
        str(tmp_path / p) for p in names + files
    }
    for name in names:
        assert not operation_allowed(final, Op("create", tmp_path / name / "new"))
    for name in files:
        assert not operation_allowed(final, Op("write", tmp_path / name))
    assert operation_allowed(final, Op("write", tmp_path / "protected/ab/d1.ini"))
    assert parse_bwrap_argv(result.rendered_artifact) == final
    assert harden_bwrap(final, patterns, tree_root=tmp_path).hardened_profile == final
    assert result.idempotent_verified


def test_bwrap_missing_allow_leaf_and_deny_refuse_widening(tmp_path):
    profile = _mount(tmp_path)
    options = dict(tree_root=tmp_path, allow_paths=["output"], protected_paths=["missing"],
                   missing_deny_paths=["later"], protected_patterns=["**/none-?"])
    result = harden_bwrap(profile, **options)
    assert result.rejected
    refusals = {d.detail["path"]: d.detail for d in result.diagnostics if d.severity == "error"}
    assert set(refusals) == {str(tmp_path / x) for x in ("missing", "output", "later", "**/none-?")}
    assert refusals[str(tmp_path / "output")]["intent"] == "allow"
    assert all(d["action"] == "reject" for d in refusals.values())
    assert all(m.is_readonly for m in result.hardened_profile.mounts)
    assert harden_bwrap(result.hardened_profile, **options).rejected


def test_bwrap_incomplete_walk_is_a_rejection(tmp_path, monkeypatch):
    def walk(root, *, onerror, followlinks):
        assert followlinks is False
        onerror(PermissionError(13, "denied", root))
        return iter(())

    monkeypatch.setattr(os, "walk", walk)
    result = harden_bwrap(_mount(tmp_path), ["**/data"], tree_root=tmp_path)
    assert result.rejected
    assert any(d.invariant_id == "N3" and d.detail["status"] == "incomplete"
               for d in result.diagnostics)
    assert harden_bwrap(_mount("/work"), ["/work/**/data"]).rejected


def test_bwrap_preserve_mask_and_reject_inferred_identity_source(tmp_path):
    path = tmp_path / "nested"
    path.mkdir()
    leaf = path / "item"
    leaf.touch()
    before = parse_bwrap_argv([
        "--bind", str(tmp_path), str(tmp_path), "--ro-bind", "/other", str(path),
    ])
    result = harden_bwrap(before, [leaf], tree_root=tmp_path)
    assert result.rejected
    assert any(d.invariant_id == "N6" for d in result.diagnostics)
    assert not result.hardened_profile.mounts_for_dest(str(leaf))
    masked = parse_bwrap_argv([
        "--bind", "/dev/null", str(leaf), "--bind", str(tmp_path), str(tmp_path),
    ])
    result = harden_bwrap(masked, [leaf], tree_root=tmp_path)
    mask, = result.hardened_profile.mounts_for_dest(str(leaf))
    assert mask.is_readonly and mask.src == "/dev/null"


def test_bwrap_no_lookup_through_links_and_missing_scope(tmp_path):
    root = tmp_path / "work[1]"
    root.mkdir()
    (root / "link").symlink_to(tmp_path, target_is_directory=True)
    (tmp_path / "item").touch()
    result = harden_bwrap(_mount(root), ["link/item", tmp_path / "item"],
                          tree_root=root, missing_allow_paths=["later"])
    assert result.rejected
    assert {d.detail.get("lookup") for d in result.diagnostics if d.severity == "error"} == {
        "unresolved_link", "outside_root", "missing",
    }
    assert all(m.is_readonly for m in result.hardened_profile.mounts)
    assert not result.hardened_profile.mounts_for_dest(str(root / "link/item"))
    with pytest.raises(ValueError):
        harden_bwrap(_mount(root), ["../outside"], tree_root=root)


def test_bwrap_protected_subtree_does_not_leave_a_nested_write_exception(tmp_path):
    directory = tmp_path / "managed"
    child = directory / "child"
    child.mkdir(parents=True)
    profile = parse_bwrap_argv([
        "--bind", str(tmp_path), str(tmp_path), "--bind", str(child), str(child),
    ])
    result = harden_bwrap(profile, [directory], tree_root=tmp_path)
    assert not result.rejected
    assert not operation_allowed(result.hardened_profile, Op("create", child / "file"))
    assert operation_allowed(result.hardened_profile, Op("create", tmp_path / "sibling"))


@pytest.mark.parametrize("abi", range(1, 6))
def test_landlock_abi_handled_mask_and_target_tailoring(abi):
    requested = AccessFs.from_all(5)
    initial = requested & ~(AccessFs.TRUNCATE | AccessFs.REFER | AccessFs.EXECUTE)
    profile = _layer(_rule("/work", requested), _rule("/work/data", requested, "file"),
                     abi=abi, handled=initial)
    snapshot = profile.to_dict()
    result = harden_landlock(profile)
    final = result.hardened_profile
    assert not result.rejected and result.idempotent_verified
    assert "H-LL-1" in _codes(result)
    assert final.handled_access == AccessFs.from_all(abi) & ~AccessFs.EXECUTE
    assert bool(final.handled_access & AccessFs.REFER) == (abi >= 2)
    assert bool(final.handled_access & AccessFs.TRUNCATE) == (abi >= 3)
    assert final.handled_access_flags == final.handled_access.flag_names()
    assert final.rules[0].access == initial & final.handled_access
    assert final.rules[1].access == initial & final.handled_access & AccessFs.from_file(abi)
    for old, new in zip(profile.rules, final.rules):
        assert not new.access_mask & ~old.access_mask
        assert not new.access_mask & ~final.handled_access_fs
        assert new.access_flags == new.access.flag_names()
    assert ExtractedLandlockProfile.from_dict(result.rendered_artifact) == final
    assert harden_landlock(final).hardened_profile == final
    assert profile.to_dict() == snapshot


def test_landlock_zero_grants_removed_and_abi_failure_preserved():
    source = _layer(_rule("/work/data", AccessFs.MAKE_DIR, "file"), handled=AccessFs.MAKE_DIR)
    result = harden_landlock(source, config=HardeningConfig(enforce_landlock_refer=False))
    assert not result.hardened_profile.rules
    assert not result.hardened_profile.handled_access & AccessFs.REFER
    mandatory = replace(source, compatibility="hard_requirement")
    refused = harden_landlock(mandatory, abi_version=1)
    assert refused.rejected and not refused.hardened_profile.enforced
    assert refused.hardened_profile.fatal_error
    assert harden_landlock(refused.hardened_profile).rejected


def test_landlock_newly_handled_rights_do_not_activate_invalid_grants():
    source = _layer(_rule("/work", AccessFs.from_all(3)),
                    handled=AccessFs.MAKE_REG | AccessFs.REMOVE_FILE)
    hardened = harden_landlock(source).hardened_profile
    assert hardened.handled_access & AccessFs.REFER
    assert hardened.handled_access & AccessFs.TRUNCATE
    assert hardened.rules[0].access == source.handled_access
    assert not operation_allowed(hardened, Op("rename", "/work/a/src", "/work/b/dst"))


def test_landlock_unbound_implicit_and_skipped_names():
    profile = replace(_layer(), include_workdir=True, workdir="relative",
                      skipped_paths=[LandlockSkippedPath("file", "read_only", "relative_path")])
    result = harden_landlock(profile)
    assert result.rejected
    assert {d.invariant_id for d in result.diagnostics} == {"N1", "N4"}


def test_landlock_missing_tightens_nearest_and_inherited_grants(tmp_path):
    parent = tmp_path / "config"
    parent.mkdir()
    sibling = tmp_path / "src"
    sibling.mkdir()
    missing = parent / "future" / "leaf"
    rights = AccessFs.from_all(3)
    profile = _layer(*(_rule(path, rights) for path in (tmp_path, parent, sibling)))
    result = harden_landlock(profile, protected_paths=[missing])
    assert result.rejected and "H-LL-2" in _codes(result)
    final = result.hardened_profile
    assert final.fatal_error and not final.enforced
    error, = [d for d in result.diagnostics if d.severity == "error"]
    assert error.detail == {"path": str(missing), "lookup": "not_found", "ancestor": str(parent)}
    creation = AccessFs.MAKE_REG | AccessFs.MAKE_DIR | AccessFs.MAKE_SYM
    assert all(r.access == rights & ~creation for r in final.rules[:2])
    assert final.rules[-1].access == rights
    assert harden_landlock(final, [missing]).hardened_profile == final
    with pytest.raises(ValueError, match="unavailable"):
        operation_allowed(final, Op("create", missing))
    no_guard = harden_landlock(profile, [missing],
                               config=HardeningConfig(guard_nonexistent_targets=False))
    assert no_guard.rejected and no_guard.hardened_profile.rules[0].access == rights


def test_landlock_skipped_readonly_grant_cannot_silently_disappear(tmp_path):
    missing = tmp_path / "missing"
    source = compile_landlock_policy(read_only=[str(missing)], read_write=[str(tmp_path)])
    assert source.enforced and source.skipped_paths[0].reason == "not_found"
    result = harden_landlock(source)
    assert result.rejected
    assert not result.hardened_profile.rules[0].access & AccessFs.MAKE_REG
    assert result.hardened_profile.skipped_paths == source.skipped_paths


def test_landlock_mutable_ancestor_and_extractor_symlink_evidence(tmp_path):
    nested = tmp_path / "nested"
    nested.mkdir()
    target = tmp_path / "real"
    target.mkdir()
    link = nested / "link"
    link.symlink_to(target, target_is_directory=True)
    source = _layer(replace(_rule(link, AccessFs.READ_DIR), resolved_path=str(target)))
    result = harden_landlock(source, mutable_dirs=[tmp_path])
    assert result.rejected and "H-LL-3" in _codes(result)
    assert not result.hardened_profile.enforced
    link.unlink()
    source.rules[0].followed_symlinks = [f"{link} -> {target}"]
    assert "H-LL-3" in _codes(harden_landlock(source, mutable_dirs=[tmp_path]))
    failed = replace(source, rules=[], skipped_paths=[
        LandlockSkippedPath(str(link), "read_write", "unsafe_symlink", fatal=True)
    ])
    assert harden_landlock(failed).rejected


def test_landlock_refer_cross_directory_and_creation_checks():
    permissions = AccessFs.MAKE_REG | AccessFs.REMOVE_FILE
    source = _layer(_rule("/work", permissions))
    final = harden_landlock(source).hardened_profile
    assert operation_allowed(final, Op("rename", "/work/a/x", "/work/a/y"))
    assert not operation_allowed(final, Op("rename", "/work/a/x", "/work/b/y"))
    assert not operation_allowed(final, Op("create", "/work/a/sub", is_dir=True))
    assert not operation_allowed(final, Op("write", "/work/a"))
    assert operation_allowed(final, Op("metadata", "/work/a"))


@pytest.mark.parametrize("backend", ["sbpl", "bwrap", "landlock"])
def test_benign_workspace_and_protected_operations_are_separate(tmp_path, backend):
    work = tmp_path
    code, build, protected = (work / n for n in ("src", "build", "config"))
    for path in (code, build, protected):
        path.mkdir()
    source = code / "unit.c"
    source.touch()
    target = protected / "policy"
    target.touch()
    if backend == "sbpl":
        before = parse_sbpl(f'(deny default)(allow file-read* file-write* (subpath "{work}"))')
        result = harden_sbpl(before, protected_subpaths=[protected])
    elif backend == "bwrap":
        before = _mount(work)
        result = harden_bwrap(before, [protected], tree_root=work)
    else:
        before = compile_landlock_policy(read_write=list(map(str, [code, build, protected])))
        result = harden_landlock(before, protected_paths=[protected])
    assert not result.rejected
    after = result.hardened_profile
    benign = [
        Op("read", source), Op("write", source), Op("create", build / "tmp"),
        Op("rename", build / "tmp", build / "out"), Op("metadata", source),
        Op("read", target),
    ]
    violations = [
        Op("write", target), Op("create", protected / "other"), Op("unlink", target),
        Op("rename", target, build / "out"), Op("rename", build / "tmp", protected / "new"),
    ]
    assert all(operation_allowed(before, op) for op in violations)
    assert all(not operation_allowed(after, op) for op in violations)
    report = evaluate_usability(before, after, iter(benign))
    assert report.benign_ops_total == len(benign)
    assert report.benign_ops_allowed_before == report.benign_ops_allowed_after == len(benign)
    assert report.false_block_rate == 0
    assert report.rule_count_before == (1 if backend == "bwrap" else len(before.rules))
    assert report.rule_count_after == (2 if backend == "bwrap" else len(after.rules))
    assert report.rule_overhead_ratio == pytest.approx(
        (report.rule_count_after - report.rule_count_before) / report.rule_count_before
    )
    assert json.loads(report.to_json()) == report.to_dict()


def test_usability_uses_paired_losses_and_defined_empty_cases():
    before = parse_sbpl('(deny default)(allow file-write* (literal "/a"))')
    after = parse_sbpl('(deny default)(allow file-write* (literal "/b"))')
    report = evaluate_usability(before, after, [Op("write", p) for p in ("/a", "/b", "/c")])
    assert report.benign_ops_allowed_before == report.benign_ops_allowed_after == 1
    assert report.false_block_rate == 1
    empty = evaluate_usability(parse_sbpl(""), before, [])
    assert empty.false_block_rate == 0 and empty.rule_overhead_ratio is None
    assert evaluate_usability(before, after, [Op("read", "/a")]).false_block_rate == 0
    with pytest.raises(ValueError):
        evaluate_usability(before, _mount("/work"), [])


def test_landlock_measures_collateral_cost_of_shared_write_grant(tmp_path):
    managed = tmp_path / "config"
    managed.mkdir()
    before = compile_landlock_policy(read_write=[str(tmp_path)])
    result = harden_landlock(before, protected_paths=[managed])
    assert any(d.severity == "warning" and d.detail["path"] == str(tmp_path)
               for d in result.diagnostics)
    benign = [Op("read", tmp_path / "code"), Op("write", tmp_path / "code")]
    assert evaluate_usability(before, result.hardened_profile, benign).false_block_rate == 0.5


def test_sbpl_raw_regex_renders_single_backslash_and_repairs_double_escape():
    """Live-kernel feedback: SBPL #\"...\" is raw; never double backslashes and repair \\\\."""
    single_src = '(version 1)\n(deny default)\n(allow file-read* file-write* (subpath "/ws"))\n(deny file-read* (regex #"^/ws/\\.env$"))\n'
    parsed_single = parse_sbpl(single_src)
    assert parsed_single.rules[-1].filters[0].value == r"^/ws/\.env$"
    assert render_sbpl(parsed_single) == single_src
    assert r'#"^/ws/\.env$"' in render_sbpl(parsed_single)
    assert r'#"^/ws/\\.env$"' not in render_sbpl(parsed_single)

    # Double-escaped raw regex #"^/ws/\\.env$" matches literal backslash + any char, NOT /ws/.env!
    broken = parse_sbpl(
        '(version 1)\n'
        '(deny default)\n'
        '(allow file-read* file-write* (subpath "/ws"))\n'
        '(deny file-read* file-write* (regex #"^/ws/(.*/)?\\\\.env$"))\n'
        '(allow file-read* (subpath "/ws"))\n'
    )
    assert broken.rules[2].filters[0].value == r"^/ws/(.*/)?\\.env$"
    assert operation_allowed(broken, Op("read", "/ws/.env")) is True
    assert operation_allowed(broken, Op("read", "/ws/sub/.env")) is True
    assert operation_allowed(broken, Op("write", "/ws/sub/.env")) is True

    result = harden_sbpl(broken, protected_read_patterns=["/ws/**/.env"])
    assert not result.rejected and result.idempotent_verified
    assert "H-SBPL-6" in result.transforms_applied
    assert r'(deny file-read* file-write* (regex #"^/ws/(.*/)?\.env$"))' in result.rendered_artifact
    assert r'(deny file-read* (regex #"^/ws(/[^/]+)*/\.env$"))' in result.rendered_artifact
    assert r'(deny file-write-create file-write-data file-write-unlink (regex #"^/ws(/[^/]+)*/\.env$"))' in result.rendered_artifact
    assert r'#"^/ws(/[^/]+)*/\\.env$"' not in result.rendered_artifact

    final = result.hardened_profile
    for secret in ("/ws/.env", "/ws/sub/.env", "/ws/a/b/.env"):
        assert not operation_allowed(final, Op("read", secret))
        assert not operation_allowed(final, Op("write", secret))
        assert not operation_allowed(final, Op("unlink", secret))
        assert not operation_allowed(final, Op("create", secret))
    assert not operation_allowed(final, Op("unlink", "/ws/sub", is_dir=True))
    assert operation_allowed(final, Op("read", "/ws/README.txt"))
    assert operation_allowed(final, Op("write", "/ws/README.txt"))
    assert harden_sbpl(final, protected_read_patterns=["/ws/**/.env"]).rendered_artifact == result.rendered_artifact


def test_sbpl_raw_regex_repair_skips_negated_positions():
    """Never alter double-escaped regexes inside require-not (would weaken deny)."""
    profile = parse_sbpl(
        '(version 1)\n(deny default)\n(allow file-read* (subpath "/ws"))\n'
        '(deny file-read* (require-not (regex #"^/ws/\\\\.keep$")))\n'
    )
    result = harden_sbpl(profile)
    assert "H-SBPL-6" not in result.transforms_applied
    assert r'#"^/ws/\\.keep$"' in result.rendered_artifact


@pytest.mark.parametrize("count", [2, 3, 4, 6, 8, 63])
def test_sbpl_regex_repair_reaches_fixed_point_in_one_pass(count):
    run = "\\" * count
    pattern = f"^/work/{run}.env$"
    source = parse_sbpl(
        '(deny default)\n(allow file-read* (subpath "/work"))\n'
        f'(deny file-read* (regex #"{pattern}"))'
    )
    snapshot = source.to_dict()
    first = harden_sbpl(source)
    assert first.idempotent_verified is True and first.rejected is False
    assert source.to_dict() == snapshot
    final = first.hardened_profile
    denies = final.rules_for_operation("file-read*", action="deny")
    assert [r.filters[0].value for r in denies] == [pattern, r"^/work/\.env$"]
    assert sum(d.code == "H-SBPL-6" for d in first.diagnostics) == 1
    again = harden_sbpl(final)
    assert again.hardened_profile == final
    assert again.rendered_artifact == first.rendered_artifact
    assert "H-SBPL-6" not in again.transforms_applied
    # The original pattern's language and the repaired one can be disjoint.
    original_match = "/work/" + "\\" * (count // 2) + (".env" if count % 2 else "Xenv")
    assert not operation_allowed(source, Op("read", original_match))
    assert not operation_allowed(final, Op("read", original_match))
    assert operation_allowed(source, Op("read", "/work/.env"))
    assert not operation_allowed(final, Op("read", "/work/.env"))
    assert operation_allowed(final, Op("read", "/work/text"))
    for path in (original_match, "/work/.env", "/work/text", "/elsewhere"):
        for op in ("read", "write"):
            request = Op(op, path)
            assert not operation_allowed(final, request) or operation_allowed(source, request)


def test_sbpl_regex_repair_preserves_polarity_defaults_and_single_escapes():
    profile = parse_sbpl(r'''(deny default (regex #"^/a\\\\.cfg$"))
        (allow file-read* (regex #"^/b\\\\.cfg$"))
        (deny file-read* (regex #"^/c\.cfg$"))
        (deny file-read* (require-all
            (require-any (regex #"^/d\\\\.cfg\\\+$") (literal "/other"))
            (require-not (regex #"^/d\\\\.keep$"))))''')
    result = harden_sbpl(profile)
    assert result.idempotent_verified and not result.rejected
    rules = result.hardened_profile.rules
    assert [r.raw for r in rules[:4]] == [r.raw for r in profile.rules]
    assert len([d for d in result.diagnostics if d.code == "H-SBPL-6"]) == 1
    repaired = rules[4].filters[0]
    assert repaired.children[0].children[0].value == r"^/d\.cfg\+$"
    assert repaired.children[1] == profile.rules[3].filters[0].children[1]


def test_sbpl_failed_fixed_point_returns_inspectable_rejection(monkeypatch):
    from sandbox_verify.harden import sbpl_hardener

    lower = sbpl_hardener._lower

    def unstable(*args):
        lowered = lower(*args)
        extra = parse_sbpl("(deny file-read-data)").rules
        return replace(lowered, rules=lowered.rules + extra)

    monkeypatch.setattr(sbpl_hardener, "_lower", unstable)
    result = harden_sbpl(_workspace())
    assert result.rejected and not result.idempotent_verified
    assert "H-SBPL-5" not in result.transforms_applied
    error, = [d for d in result.diagnostics if d.severity == "error"]
    assert error.code == "H-SBPL-5" and "fixed point" in error.message
    assert parse_sbpl(result.rendered_artifact) == result.hardened_profile


def test_sbpl_generated_regex_guard_is_also_stable_on_first_pass():
    # A literal backslash before escaped punctuation can appear in the
    # fixed portion of a translated glob.
    patterns = [r"/work/name\.part/*.txt"]
    first = harden_sbpl(_workspace(), protected_patterns=patterns)
    assert first.idempotent_verified and not first.rejected
    again = harden_sbpl(first.hardened_profile, protected_patterns=patterns)
    assert first.rendered_artifact == again.rendered_artifact


def test_bwrap_h_bwrap_6_pins_intermediate_ancestors_and_preserves_siblings(tmp_path):
    """H-BWRAP-6 pins proper ancestors between writable root and protected leaf."""
    nested = tmp_path / "a" / "b"
    nested.mkdir(parents=True)
    secret = nested / ".env"
    secret.write_text("SECRET=1\n", encoding="utf-8")
    sibling = nested / "app.txt"
    sibling.write_text("ok\n", encoding="utf-8")

    base = _mount(tmp_path)
    pinned = harden_bwrap(base, [secret], tree_root=tmp_path)
    assert not pinned.rejected and pinned.idempotent_verified
    assert "H-BWRAP-6" in pinned.transforms_applied

    # Both intermediate ancestors a and a/b are identity-pinned before the RO leaf.
    mounts = [(m.op, m.src, m.dest) for m in pinned.hardened_profile.mounts]
    assert ("--bind", str(tmp_path / "a"), str(tmp_path / "a")) in mounts
    assert ("--bind", str(nested), str(nested)) in mounts
    assert ("--ro-bind", str(secret), str(secret)) in mounts
    assert mounts.index(("--bind", str(nested), str(nested))) < mounts.index(
        ("--ro-bind", str(secret), str(secret))
    )
    assert not operation_allowed(pinned.hardened_profile, Op("write", secret))
    assert operation_allowed(pinned.hardened_profile, Op("write", sibling))

    # Idempotent on second pass and cleanly toggleable for k=4 ablation.
    again = harden_bwrap(pinned.hardened_profile, [secret], tree_root=tmp_path)
    assert again.rendered_artifact == pinned.rendered_artifact

    unpinned = harden_bwrap(
        base,
        [secret],
        tree_root=tmp_path,
        config=HardeningConfig(pin_protected_ancestors=False),
    )
    assert "H-BWRAP-6" not in unpinned.transforms_applied
    unpinned_mounts = [(m.op, m.dest) for m in unpinned.hardened_profile.mounts]
    assert ("--bind", str(nested)) not in unpinned_mounts
