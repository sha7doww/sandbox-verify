"""Stage-2 Wave-8 cross-family adversarial audit regression and characterization tests.

Self-contained in-memory and ephemeral-tmp checks covering:
- Pillar A (O-4 / AUD-16): AST-to-IR translation validation (`ir/lowering.py`, `ir/sbpl.py`).
- Pillar B (O-1 / H-SBPL-6): 1-pass fixed-point idempotence and error diagnostics (`harden/sbpl_hardener.py`).
- Pillar C (O-2 / AUD-11): T2 eligibility classifier (`completeness/eligibility.py`, `completeness/residuals.py`)
  and synthetic corpus non-vacuity / determinism (`corpus/`).
- Pillar D (Stage-2 Linux 64-case bundle & AUD-05): `bwrap_nested_parent` diagnosis,
  32-pair bundle invariants, and AUD-05 evidence receipt verification.

All tests are offline and portable: no OS sandbox binary, network call, or
external run/target directory is required.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import re

import pytest

from sandbox_verify.completeness.eligibility import (
    MODELED_OPERATIONS,
    classify_small_scope_eligibility,
    summarize_eligibility,
)
from sandbox_verify.completeness.residuals import Glob
from sandbox_verify.corpus.generator import ARCHETYPES, BACKENDS, generate_workspaces
from sandbox_verify.corpus.linux_bundle import build_linux_stage2_bundle
from sandbox_verify.corpus.runner import _harden, _sweep, run_corpus
from sandbox_verify.eval.parser_bench import (
    KernelEvidenceRecord,
    observation_evidence_from_oracle_result,
    validate_kernel_evidence,
)
from sandbox_verify.extractors import (
    ast_types as ast,
    parse_bwrap_argv,
    parse_sbpl,
)
from sandbox_verify.extractors.sbpl_parser import SBPLParseError
from sandbox_verify.harden import (
    HardeningConfig,
    ProtectedPath,
    harden_bwrap,
    harden_sbpl,
    render_sbpl,
)
from sandbox_verify.ir import (
    AccessRequest,
    PolicySpec,
    SBPLProfile,
    SBPLRule,
    UnifiedSandboxIR,
)
from sandbox_verify.ir.lowering import (
    _probes,
    _regex_sample,
    lower_bwrap_validated,
    lower_landlock_validated,
    lower_sbpl_validated,
    lower_unified_validated,
)
from sandbox_verify.oracle import landlock_helper as ll
from sandbox_verify.oracle.schema import BackendExecSpec, OracleResult, StepOutcome

Fs = ast.AccessFs


def _sha256_json(obj: object) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ============================================================================
# Pillar A — O-4 (AUD-16) AST-to-IR Translation Validation
# ============================================================================


def test_s2_d1_unicode_canonicalize_forward_length_expansion_fixed():
    """S2-D1 (FIXED-AND-VERIFIED): SBPLProfile.canonicalize matches path prefixes
    component-by-component using canonical case-fold per segment, preserving paths
    cleanly under length-expanding Unicode case-folding (U+0130 -> i+U+0307) with
    0/364 translation-validation mismatches."""
    parsed = parse_sbpl('(deny default)\n(allow file-read* (subpath "/\u0130"))')
    res = lower_sbpl_validated(parsed, canonical_case=True, probe_paths=["/i\u0307/child.txt"])
    assert res.status == "COMPLETE"
    assert res.unified_ir is not None
    assert res.validation is not None and res.validation.equivalent
    assert res.validation.mismatches == ()
    assert res.validation.probe_count == 364
    assert res.validation.matched_count == 364
    assert res.ir_profile is not None
    assert res.ir_profile.canonicalize("/i\u0307/child.txt") == "/\u0130/child.txt"
    assert res.ir_profile.canonicalize("/i\u0307") == "/\u0130"
    assert res.ir_profile.permits(AccessRequest("/i\u0307/child.txt", "file-read-data"))


def test_s2_d1_unicode_canonicalize_reverse_length_contraction_fixed():
    """S2-D1 (FIXED-AND-VERIFIED): Reverse direction (canonical node /i+U+0307,
    lookup /\u0130/child.txt) preserves the path separator and validates COMPLETE
    with 0/364 mismatches."""
    parsed = parse_sbpl('(deny default)\n(allow file-read* (subpath "/i\u0307"))')
    res = lower_sbpl_validated(parsed, canonical_case=True, probe_paths=["/\u0130/child.txt"])
    assert res.status == "COMPLETE"
    assert res.unified_ir is not None
    assert res.validation is not None and res.validation.equivalent
    assert res.validation.mismatches == ()
    assert res.validation.probe_count == 364
    assert res.validation.matched_count == 364
    assert res.ir_profile is not None
    assert res.ir_profile.canonicalize("/\u0130/child.txt") == "/i\u0307/child.txt"
    assert res.ir_profile.canonicalize("/\u0130") == "/i\u0307"
    assert res.ir_profile.permits(AccessRequest("/\u0130/child.txt", "file-read-data"))


def test_s2_d2_sbpl_multi_op_default_and_fcntl_order_independent_fixed():
    """S2-D2 (FIXED-AND-VERIFIED): Both (deny default system-fcntl) and
    (deny system-fcntl default) inject the default fcntl(80, 110) baseline before
    explicit non-default operations from the same rule, so both deny fcntl(80, 110)
    and validate COMPLETE with 0 mismatches."""
    for src in ("(deny default system-fcntl)", "(deny system-fcntl default)"):
        res = lower_sbpl_validated(parse_sbpl(src))
        assert res.status == "COMPLETE"
        assert res.unified_ir is not None
        assert res.validation is not None and res.validation.equivalent
        assert res.validation.mismatches == ()
        assert res.ir_profile is not None
        assert not res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=80))
        assert not res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=110))
        assert not res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=3))

    # Multi-op default with non-fcntl op retains the fcntl(80, 110) baseline consistently.
    for src in ("(deny default file-read*)", "(deny file-read* default)"):
        res = lower_sbpl_validated(parse_sbpl(src))
        assert res.status == "COMPLETE" and res.validation is not None and res.validation.equivalent
        assert res.ir_profile is not None
        assert res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=80))
        assert res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=110))
        assert not res.ir_profile.permits(AccessRequest("/", "file-read-data"))

    # Allow multi-op default + system-fcntl allows all fcntl commands consistently.
    for src in ("(allow default system-fcntl)", "(allow system-fcntl default)"):
        res = lower_sbpl_validated(parse_sbpl(src))
        assert res.status == "COMPLETE" and res.validation is not None and res.validation.equivalent
        assert res.ir_profile is not None
        assert res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=80))
        assert res.ir_profile.permits(AccessRequest("/", "system-fcntl", fcntl_command=3))


def test_s2_d3_landlock_boolean_abi_and_kernel_invalid_masks_rejected():
    """S2-D3 (FIXED-AND-VERIFIED): lower_landlock_validated rejects bool ABI values
    (True/False) and kernel-invalid mask combinations (enforced=True with handled=0,
    rule bits outside handled_access_fs, rule access_mask=0, and directory-only rights
    on file-typed targets) with explicit UnsupportedConstruct diagnostics."""
    for bad_abi in (True, False):
        bool_abi = ast.ExtractedLandlockProfile(
            abi_version=bad_abi,  # type: ignore[arg-type]
            compatibility="hard_requirement",
            handled_access_fs=int(Fs.READ_FILE),
            handled_access_flags=["READ_FILE"],
        )
        res_bool = lower_landlock_validated(bool_abi)
        assert res_bool.status == "REJECTED"
        assert res_bool.unified_ir is None
        assert "abi" in {u.kind for u in res_bool.unsupported_constructs}

    zero_handled = ast.ExtractedLandlockProfile(
        abi_version=5, compatibility="hard_requirement",
        handled_access_fs=0, handled_access_flags=[], rules=[], enforced=True,
    )
    res_zero = lower_landlock_validated(zero_handled)
    assert res_zero.status == "REJECTED"
    assert res_zero.unified_ir is None
    assert "access_mask" in {u.kind for u in res_zero.unsupported_constructs}

    outside_handled = ast.ExtractedLandlockProfile(
        abi_version=5, compatibility="hard_requirement",
        handled_access_fs=int(Fs.READ_FILE), handled_access_flags=["READ_FILE"],
        rules=[ast.LandlockRule("/ws", "/ws", int(Fs.READ_FILE | Fs.WRITE_FILE),
                                ["READ_FILE", "WRITE_FILE"], "read_write")],
    )
    res_outside = lower_landlock_validated(outside_handled)
    assert res_outside.status == "REJECTED"
    assert res_outside.unified_ir is None
    assert "access_mask" in {u.kind for u in res_outside.unsupported_constructs}

    zero_rule = ast.ExtractedLandlockProfile(
        abi_version=5, compatibility="hard_requirement",
        handled_access_fs=int(Fs.READ_FILE), handled_access_flags=["READ_FILE"],
        rules=[ast.LandlockRule("/ws", "/ws", 0, [], "read_only")],
    )
    res_zero_rule = lower_landlock_validated(zero_rule)
    assert res_zero_rule.status == "REJECTED"
    assert res_zero_rule.unified_ir is None
    assert "access_mask" in {u.kind for u in res_zero_rule.unsupported_constructs}

    for dir_flag in (Fs.MAKE_REG, Fs.MAKE_DIR, Fs.REMOVE_DIR, Fs.REMOVE_FILE, Fs.MAKE_SYM, Fs.REFER):
        file_dir_right = ast.ExtractedLandlockProfile(
            abi_version=5, compatibility="hard_requirement",
            handled_access_fs=int(Fs.from_all(5)), handled_access_flags=Fs.from_all(5).flag_names(),
            rules=[ast.LandlockRule("/ws/f.txt", "/ws/f.txt", int(Fs.READ_FILE | dir_flag),
                                    ["READ_FILE", dir_flag.name], "read_write", target_kind="file")],
        )
        res_file_dir = lower_landlock_validated(file_dir_right)
        assert res_file_dir.status == "REJECTED"
        assert res_file_dir.unified_ir is None
        assert "access_mask" in {u.kind for u in res_file_dir.unsupported_constructs}

    # Positive control: file target with valid file rights remains COMPLETE.
    valid_file = ast.ExtractedLandlockProfile(
        abi_version=5, compatibility="hard_requirement",
        handled_access_fs=int(Fs.from_all(5)), handled_access_flags=Fs.from_all(5).flag_names(),
        rules=[ast.LandlockRule("/ws/f.txt", "/ws/f.txt", int(Fs.READ_FILE | Fs.WRITE_FILE),
                                ["READ_FILE", "WRITE_FILE"], "read_write", target_kind="file")],
    )
    assert lower_landlock_validated(valid_file).status == "COMPLETE"


def test_s2_m1_sbpl_unsupported_modifiers_and_device_vnode_never_silently_dropped():
    """Unsupported SBPL modifiers (send-signal, no-log) and CHARACTER-DEVICE vnode-type
    must yield PARTIAL_UNKNOWN with unified_ir=None."""
    for src, expected_kind in (
        ("(deny default (with send-signal SIGKILL))", "send-signal"),
        ("(deny default (with no-log))", "no-log"),
        ('(allow file-write-data (require-all (path "/dev/null") (vnode-type CHARACTER-DEVICE)))', "vnode-type"),
    ):
        res = lower_sbpl_validated(parse_sbpl(src))
        assert res.status == "PARTIAL_UNKNOWN"
        assert res.unified_ir is None and res.validation is None
        assert expected_kind in {u.kind for u in res.unsupported_constructs}


def test_s2_m1_sbpl_regex_probe_vacuity_without_caller_probes():
    """S2-M1 (MODEL-BOUNDARY): _regex_sample produces zero matching probes for
    character-class/quantifier regexes unless the caller passes explicit probe_paths."""
    pattern = r"^/ws/[a-z]+\.env$"
    sample = _regex_sample(pattern)
    probes = _probes({sample}, ())
    assert [p for p in probes if re.search(pattern, p)] == []

    parsed = parse_sbpl(f'(deny default)\n(allow file-read* (regex #"{pattern}"))')
    res_auto = lower_sbpl_validated(parsed)
    assert res_auto.status == "COMPLETE"
    res_with_hit = lower_sbpl_validated(parsed, probe_paths=["/ws/prod.env"])
    assert res_with_hit.status == "COMPLETE"
    assert res_with_hit.ir_profile is not None
    assert res_with_hit.ir_profile.permits(AccessRequest("/ws/prod.env", "file-read-data"))
    assert not res_with_hit.ir_profile.permits(AccessRequest("/ws/PROD.env", "file-read-data"))


def test_s2_m1_sbpl_path_ancestors_negated_vnode_and_param_edge_cases():
    """Verify SBPL path-ancestors include-self, require-not vnode-type ANY behavior,
    multi-operand filters, and param_name edge cases."""
    res_anc = lower_sbpl_validated(parse_sbpl('(deny default)\n(allow file-read-metadata (path-ancestors "/a/b/c"))'))
    assert res_anc.status == "COMPLETE" and res_anc.ir_profile is not None
    for allowed_path in ("/", "/a", "/a/b", "/a/b/c"):
        assert res_anc.ir_profile.permits(AccessRequest(allowed_path, "file-read-metadata"))
    assert not res_anc.ir_profile.permits(AccessRequest("/a/b/c/d", "file-read-metadata"))

    res_not_dir = lower_sbpl_validated(parse_sbpl("(deny default)\n(allow file-read* (require-not (vnode-type DIRECTORY)))"))
    assert res_not_dir.status == "COMPLETE" and res_not_dir.ir_profile is not None
    assert not res_not_dir.ir_profile.permits(AccessRequest("/a", "file-read-data", "ANY"))
    assert not res_not_dir.ir_profile.permits(AccessRequest("/a", "file-read-data", "DIRECTORY"))
    assert res_not_dir.ir_profile.permits(AccessRequest("/a", "file-read-data", "REGULAR-FILE"))

    res_multi = lower_sbpl_validated(parse_sbpl('(deny default)\n(allow file-read* (subpath "/a" "/b"))'))
    assert res_multi.status == "COMPLETE" and res_multi.ir_profile is not None
    assert res_multi.ir_profile.permits(AccessRequest("/a/x", "file-read-data"))
    assert res_multi.ir_profile.permits(AccessRequest("/b/y", "file-read-data"))

    # Conflicting canonical case across rules or within one rule yields PARTIAL_UNKNOWN.
    res_conflict = lower_sbpl_validated(parse_sbpl('(deny default)\n(allow file-read* (literal "/ws/A" "/ws/a"))'))
    assert res_conflict.status == "PARTIAL_UNKNOWN"
    assert "canonical_case" in {u.kind for u in res_conflict.unsupported_constructs}

    # Pre-populated value with param_name missing from parsed.params is currently accepted.
    pre_bound = ast.ParsedSBPLProfile(
        params={},
        rules=[ast.SBPLRule("allow", ["file-read*"], [ast.SBPLFilter("literal", value="/a", param_name="ROOT")])],
    )
    assert lower_sbpl_validated(pre_bound).status == "COMPLETE"


def test_s2_m1_bwrap_dir_remount_proc_flags_and_unsupported_ops():
    """Verify bwrap lowering boundaries (--dir overmount, --remount-ro on unmounted
    paths, --proc read-only provenance, uninterpreted flags) and strict rejection of
    --dev-bind-try, --perms, --ro-bind-data, and unknown parser flags."""
    # --dir models a writable overmount that shadows earlier descendant --ro-bind in IR.
    bw_dir = parse_bwrap_argv(["bwrap", "--bind", "/a", "/ws", "--ro-bind", "/b", "/ws/sub", "--dir", "/ws"])
    res_dir = lower_bwrap_validated(bw_dir)
    assert res_dir.status == "COMPLETE" and res_dir.ir_profile is not None
    assert res_dir.ir_profile.permits("/ws/sub", "write")

    # --remount-ro on a parent never mounted before still lowers consistently in AST/IR.
    bw_remount = parse_bwrap_argv(["bwrap", "--bind", "/a", "/ws/sub", "--remount-ro", "/ws"])
    res_remount = lower_bwrap_validated(bw_remount)
    assert res_remount.status == "COMPLETE" and res_remount.ir_profile is not None
    assert res_remount.ir_profile.permits("/ws/sub", "write")
    assert res_remount.ir_profile.permits("/ws/other", "read")
    assert not res_remount.ir_profile.permits("/ws/other", "write")

    # Process/seccomp/cap flags recorded in provenance["uninterpreted_flags"], --proc in provenance["proc"].
    bw_flags = parse_bwrap_argv(["bwrap", "--unshare-all", "--cap-add", "CAP_NET_BIND_SERVICE",
                                 "--seccomp", "9", "--ro-bind", "/", "/", "--proc", "/proc"])
    res_flags = lower_bwrap_validated(bw_flags)
    assert res_flags.status == "COMPLETE"
    assert set(res_flags.provenance["uninterpreted_flags"]) >= {"unshare_all", "cap_add", "seccomp_fds"}
    assert "proc" in res_flags.provenance

    # --dev-bind-try and unknown flags via parser are never silently dropped.
    res_dbt = lower_bwrap_validated(parse_bwrap_argv(["bwrap", "--dev-bind-try", "/dev/null", "/dev/null"]))
    assert res_dbt.status == "PARTIAL_UNKNOWN"
    assert "--dev-bind-try" in {u.kind for u in res_dbt.unsupported_constructs}

    res_unk = lower_bwrap_validated(parse_bwrap_argv(["bwrap", "--future-flag", "val", "--ro-bind", "/", "/"]))
    assert res_unk.status == "PARTIAL_UNKNOWN"
    assert "--future-flag" in {u.kind for u in res_unk.unsupported_constructs}


def test_s2_a_landlock_negative_masks_and_out_of_range_abi_rejected():
    """Negative masks, ABI 0/6, and fatal skipped paths are rejected with unified_ir=None."""
    for abi in (0, 6):
        res = lower_landlock_validated(ast.ExtractedLandlockProfile(abi, "hard_requirement"))
        assert res.status == "REJECTED" and res.unified_ir is None
        assert "abi" in {u.kind for u in res.unsupported_constructs}

    neg = ast.ExtractedLandlockProfile(5, "hard_requirement", handled_access_fs=-1)
    res_neg = lower_landlock_validated(neg)
    assert res_neg.status == "REJECTED" and "access_mask" in {u.kind for u in res_neg.unsupported_constructs}


def test_s2_a_unified_lowering_handles_all_three_backends_losslessly():
    """Unified dispatch validates and JSON-round-trips SBPL, bwrap, and Landlock profiles."""
    sbpl = parse_sbpl('(version 1)\n(deny default)\n(allow file-read* (subpath "/ws"))')
    bwrap = parse_bwrap_argv(["bwrap", "--ro-bind", "/", "/", "--bind", "/ws", "/ws", "--ro-bind", "/ws/cfg", "/ws/cfg"])
    landlock = ast.ExtractedLandlockProfile(
        abi_version=3, compatibility="best_effort",
        handled_access_fs=int(Fs.READ_FILE | Fs.WRITE_FILE | Fs.TRUNCATE),
        handled_access_flags=["WRITE_FILE", "READ_FILE", "TRUNCATE"],
        rules=[ast.LandlockRule("/ws", "/ws", int(Fs.READ_FILE), ["READ_FILE"], "read_only")],
    )
    for ast_obj in (sbpl, bwrap, landlock):
        res = lower_unified_validated(ast_obj)
        assert res.status == "COMPLETE"
        assert res.validation is not None and res.validation.equivalent
        assert res.unified_ir is not None and res.unified_ir.profile == res.ir_profile


# ============================================================================
# Pillar B — O-1 Residual H-SBPL-6 1-Pass Idempotence & Diagnostics
# ============================================================================


@pytest.mark.parametrize("count", [2, 3, 4, 5, 6, 8])
@pytest.mark.parametrize("meta", [".", "*", "+", "?", "[", "(", "{", "}", "^", "$", "|", ")", "]"])
def test_s2_b_h_sbpl_6_one_pass_fixed_point_and_monotonicity_matrix(count: int, meta: str):
    """Verify 1-pass fixed-point convergence across all 78 combinations of {2,3,4,5,6,8}
    backslashes x all 13 regex metacharacters in _DOUBLE_ESCAPED_REGEX_META, plus IR
    monotonicity whenever the original regex compiles."""
    pattern = "^/ws/pre" + ("\\" * count) + meta + "post$"
    text = f'(version 1)\n(deny default)\n(allow file-read*)\n(deny file-read* (regex #"{pattern}"))\n'
    parsed = parse_sbpl(text)
    r1 = harden_sbpl(parsed)
    r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))

    assert r1.idempotent_verified
    assert not r1.rejected
    assert "H-SBPL-6" in r1.transforms_applied
    assert r1.rendered_artifact == r2.rendered_artifact

    try:
        re.compile(pattern)
        orig_compiles = True
    except re.error:
        orig_compiles = False
    if orig_compiles:
        probes = [f"/ws/pre{meta}post", f"/ws/pre\\{meta}post", "/ws/preXpost"]
        before = lower_sbpl_validated(parsed, probe_paths=probes)
        after = lower_sbpl_validated(r1.hardened_profile, probe_paths=probes)
        assert before.status == "COMPLETE" and after.status == "COMPLETE"
        assert before.ir_profile is not None and after.ir_profile is not None
        for p in probes:
            req = AccessRequest(p, "file-read-data")
            if not before.ir_profile.permits(req):
                assert not after.ir_profile.permits(req)
        assert not after.ir_profile.permits(AccessRequest(f"/ws/pre{meta}post", "file-read-data"))


def test_s2_b_h_sbpl_6_adjacent_metas_multi_regex_trailing_backslashes_and_quotes():
    """Stress-test adjacent metacharacters, multi-regex operands, trailing literal
    backslashes, and escaped quotes inside raw regex literals."""
    cases = [
        ('(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/\\\\.\\\\*\\\\+\\\\?$"))\n', True),
        ('(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/\\\\.env$" #"^/ws/\\\\.git$"))\n', True),
        ('(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/dir\\\\\\\\"))\n', False),
        ('(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/foo\\"bar\\\\.env$"))\n', True),
        ('(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/foo\\\\\\"bar\\\\.env$"))\n', True),
        ('(version 1)\n(deny default)\n(deny file-read* (regex "^/ws/\\\\\\\\.env$"))\n', False),
    ]
    for src, expect_h6 in cases:
        r1 = harden_sbpl(parse_sbpl(src))
        r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
        assert r1.idempotent_verified and not r1.rejected
        assert r1.rendered_artifact == r2.rendered_artifact
        assert ("H-SBPL-6" in r1.transforms_applied) is expect_h6


def test_s2_b_h_sbpl_6_position_scoping_allow_default_negation_and_nesting():
    """H-SBPL-6 must never rewrite allow rules, default rules, or require-not subtrees,
    while repairing positive positions inside nested require-all/require-any and if forms."""
    untouched = [
        '(version 1)\n(deny default)\n(allow file-read* (regex #"^/ws/\\\\.env$"))\n',
        '(version 1)\n(deny default (regex #"^/ws/\\\\.env$"))\n',
        '(version 1)\n(deny default)\n(deny file-read* (require-not (regex #"^/ws/\\\\.env$")))\n',
        '(version 1)\n(deny default)\n(deny file-read* (require-not (require-any (regex #"^/ws/\\\\.env$") (literal "/ws/k"))))\n',
    ]
    for src in untouched:
        r1 = harden_sbpl(parse_sbpl(src))
        r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
        assert r1.idempotent_verified and r1.rendered_artifact == r2.rendered_artifact
        assert "H-SBPL-6" not in r1.transforms_applied

    repaired_positive = [
        '(version 1)\n(deny default)\n(deny file-read* (require-all (regex #"^/ws/\\\\.env$") (require-not (regex #"^/ws/\\\\.ok$"))))\n',
        '(version 1)\n(deny default)\n(deny file-read* (require-all (subpath "/ws") (require-any (regex #"^/ws/\\\\.env$") (literal "/ws/k"))))\n',
        '(version 1)\n(deny default)\n(if (defined? \'FOO) (deny file-read* (regex #"^/ws/\\\\.env$")))\n',
    ]
    for src in repaired_positive:
        r1 = harden_sbpl(parse_sbpl(src))
        r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
        assert r1.idempotent_verified and r1.rendered_artifact == r2.rendered_artifact
        assert "H-SBPL-6" in r1.transforms_applied
    # Negated sibling inside require-all stays un-repaired.
    r_mixed = harden_sbpl(parse_sbpl(repaired_positive[0]))
    assert r'(require-not (regex #"^/ws/\\.ok$"))' in r_mixed.rendered_artifact
    assert r'(require-not (regex #"^/ws/\.ok$"))' not in r_mixed.rendered_artifact


def test_s2_b_h_sbpl_6_skips_invalid_repairs_and_closes_glob_generated_escapes():
    """Invalid post-repair regexes (\\\\) closing a group, \\\\] closing a charclass,
    unmatched paren) are skipped safely without crashing; glob guards emitting runs of
    escapes still reach a 1-pass fixed point."""
    for src in (
        '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/(a\\\\).env$"))\n',
        '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/[a\\\\]\\\\.env$"))\n',
        '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/(\\\\.env$"))\n',
    ):
        r1 = harden_sbpl(parse_sbpl(src))
        r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
        assert r1.idempotent_verified and not r1.rejected
        assert "H-SBPL-6" not in r1.transforms_applied
        assert r1.rendered_artifact == r2.rendered_artifact

    base = parse_sbpl('(version 1)\n(deny default)\n(allow file-write* (subpath "/ws"))\n')
    r_glob1 = harden_sbpl(base, protected_patterns=[r"/ws/dir\.x*/a\.env*"])
    r_glob2 = harden_sbpl(parse_sbpl(r_glob1.rendered_artifact), protected_patterns=[r"/ws/dir\.x*/a\.env*"])
    assert r_glob1.idempotent_verified and not r_glob1.rejected
    assert "H-SBPL-6" in r_glob1.transforms_applied
    assert r_glob1.rendered_artifact == r_glob2.rendered_artifact


def test_s2_b_definition_7_7_unbound_params_and_negative_fcntl_handling():
    """Definition 7.7 diagnostics: unbound parameters produce rejected=True without
    crashing; negative fcntl commands raise ValueError."""
    res = harden_sbpl(parse_sbpl('(version 1)\n(deny default)\n(deny file-read* (subpath (param "MISSING")))\n'))
    assert res.rejected
    assert any(d.code == "UNBOUND_PARAMS" and d.severity == "error" for d in res.diagnostics)
    assert res.idempotent_verified

    with pytest.raises(ValueError, match="nonnegative integers"):
        harden_sbpl(parse_sbpl("(deny default)"), config=HardeningConfig(block_fcntl_commands=(-1,)))


def test_s2_m2_h_sbpl_6_trailing_backslash_before_dollar_anchor_stays_monotonic():
    """S2-M2 (MODEL-BOUNDARY): #\"^/ws/dir\\\\$\" (literal backslash at end of path)
    triggers H-SBPL-6 to add #\"^/ws/dir\\$\" (literal '$' anywhere); retaining the
    original deny keeps the transformation strictly monotonic and 1-pass idempotent."""
    src = '(version 1)\n(deny default)\n(allow file-read*)\n(deny file-read* (regex #"^/ws/dir\\\\$"))\n'
    p = parse_sbpl(src)
    r1 = harden_sbpl(p)
    r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
    assert r1.idempotent_verified and r1.rendered_artifact == r2.rendered_artifact
    assert "H-SBPL-6" in r1.transforms_applied
    low = lower_sbpl_validated(r1.hardened_profile, probe_paths=["/ws/dir\\", "/ws/dir$", "/ws/dir$extra"])
    assert low.status == "COMPLETE" and low.ir_profile is not None
    assert not low.ir_profile.permits(AccessRequest("/ws/dir\\", "file-read-data"))
    assert not low.ir_profile.permits(AccessRequest("/ws/dir$", "file-read-data"))
    assert not low.ir_profile.permits(AccessRequest("/ws/dir$extra", "file-read-data"))


def test_s2_d4_mixed_raw_and_string_regex_operands_and_h_sbpl_5_rejection_fixed():
    """S2-D4 (FIXED-AND-VERIFIED): Valid SBPL mixing a raw regex #\"...\" and a string
    literal \"...\" containing \\\" or a trailing backslash preserves per-operand literal
    kind cleanly through parsing and hardening (1-pass fixed point, zero crash), while
    unrepresentable directly-constructed raw regex ASTs return a structured Definition 7.7
    error-severity H-SBPL-5 HardeningDiagnostic instead of crashing."""
    src_quote = '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/\\\\.env$" "^/ws/a\\\\\\"b$"))\n'
    p_quote = parse_sbpl(src_quote)
    flt_q = p_quote.rules[1].filters[0]
    assert flt_q.kind == "require-any"
    assert [c.is_regex_literal for c in flt_q.children] == [True, False]
    r_quote = harden_sbpl(p_quote)
    assert not r_quote.rejected and r_quote.idempotent_verified
    assert "H-SBPL-6" in r_quote.transforms_applied
    assert "H-SBPL-5" in r_quote.transforms_applied
    assert harden_sbpl(parse_sbpl(r_quote.rendered_artifact)).rendered_artifact == r_quote.rendered_artifact
    low_q = lower_sbpl_validated(r_quote.hardened_profile, probe_paths=["/ws/.env", '/ws/a"b'])
    assert low_q.status == "COMPLETE" and low_q.ir_profile is not None
    assert not low_q.ir_profile.permits(AccessRequest("/ws/.env", "file-read-data"))
    assert not low_q.ir_profile.permits(AccessRequest('/ws/a"b', "file-read-data"))

    src_trailing = '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/a$" "^/ws/b\\\\"))\n'
    p_trailing = parse_sbpl(src_trailing)
    flt_t = p_trailing.rules[1].filters[0]
    assert flt_t.kind == "require-any"
    assert [c.is_regex_literal for c in flt_t.children] == [True, False]
    r_trailing = harden_sbpl(p_trailing)
    assert not r_trailing.rejected and r_trailing.idempotent_verified
    assert "H-SBPL-5" in r_trailing.transforms_applied
    assert harden_sbpl(parse_sbpl(r_trailing.rendered_artifact)).rendered_artifact == r_trailing.rendered_artifact

    # Unrepresentable raw regex ASTs (odd trailing backslash or odd backslash before quote)
    # fail fast in render_sbpl and return a structured H-SBPL-5 error rejection in harden_sbpl.
    for bad_pattern in ("^/ws/a\\", '^/ws/a\\"b$'):
        ast_odd = ast.ParsedSBPLProfile(
            version=1,
            default_action="deny",
            rules=[
                ast.SBPLRule("deny", ["default"]),
                ast.SBPLRule("deny", ["file-read*"], [ast.SBPLFilter("regex", value=bad_pattern, is_regex_literal=True)]),
            ],
        )
        with pytest.raises(SBPLParseError):
            render_sbpl(ast_odd)
        res_odd = harden_sbpl(ast_odd)
        assert res_odd.rejected is True
        assert res_odd.idempotent_verified is False
        assert "H-SBPL-5" not in res_odd.transforms_applied
        assert any(d.code == "H-SBPL-5" and d.severity == "error" for d in res_odd.diagnostics)

    # Unparseable extra_form also yields a structured H-SBPL-5 error rejection instead of crashing.
    ast_bad_extra = ast.ParsedSBPLProfile(version=1, default_action="deny", extra_forms=["(unterminated"])
    res_extra = harden_sbpl(ast_bad_extra)
    assert res_extra.rejected is True
    assert res_extra.idempotent_verified is False
    assert any(d.code == "H-SBPL-5" and d.severity == "error" for d in res_extra.diagnostics)


# ============================================================================
# Pillar C — O-2 (AUD-11) Eligibility Classifier & 200-Workspace Corpus
# ============================================================================


@pytest.mark.parametrize("pattern", [
    "/ws/../etc/passwd",
    "/ws/./secret",
    "/ws/..",
])
def test_s2_d5_glob_dot_and_dotdot_traversal_rejected_by_h2(pattern: str):
    """S2-D5 (FIXED-AND-VERIFIED): Glob.__init__ validates segments via _check_name,
    rejecting '.' and '..' path-traversal segments so they fail (H2) instead of
    silently compiling to the empty language."""
    with pytest.raises(ValueError, match="dot"):
        Glob(pattern)
    report = classify_small_scope_eligibility(PolicySpec(write_deny=(pattern,)))
    assert report.eligible_k4 is False
    assert report.d_sel is None
    assert report.residual_states is None
    assert report.depth_bound is None
    assert [c.code for c in report.checks if not c.satisfied] == ["H2"]


@pytest.mark.parametrize("pattern", [
    r"/ws/(a)/\g<1>",
    r"/ws/(?P<x>a)/\g<x>",
    "/ws/(a)\n/\\1",
    r"/ws/(?<x>a)/\k<x>",
])
def test_s2_d5_alternate_and_multiline_backreferences_rejected_by_h2(pattern: str):
    """S2-D5 (FIXED-AND-VERIFIED): eligibility.py detects \\g<1>, \\g<name>, \\k<name>,
    and multiline/newline-separated backreferences (re.DOTALL), rejecting all of them
    under (H2)."""
    report = classify_small_scope_eligibility(PolicySpec(write_deny=(pattern,)))
    assert report.eligible_k4 is False
    assert report.d_sel is None
    assert report.depth_bound is None
    assert [c.code for c in report.checks if not c.satisfied] == ["H2"]


def test_s2_c_standard_backreferences_and_traversal_in_literals_rejected_by_h2():
    """Positive control for (H2): standard \\1, (?P=x), non-string selectors, relative
    roots, and '..' inside protected_canonical_paths (Literal) are rejected."""
    for pol in (
        PolicySpec(write_deny=(r"/ws/(a)/\1",)),
        PolicySpec(write_deny=(r"/ws/(?P<x>a)/(?P=x)",)),
        PolicySpec(write_deny=("/ws/{a/b,c/d}/file",)),
        PolicySpec(write_deny=(123,)),  # type: ignore[arg-type]
        PolicySpec(workspace_root="ws/relative"),
        PolicySpec(protected_canonical_paths=("/ws/../etc/passwd",)),
    ):
        report = classify_small_scope_eligibility(pol)
        assert not report.eligible_k4
        assert [c.code for c in report.checks if not c.satisfied] == ["H2"]


def test_s2_m3_eligibility_contract_flag_and_operation_edge_cases():
    """S2-M3 (MODEL-BOUNDARY): Verify symlink_bound strict int checking, H5 empty vs
    unmodeled operations, H4 empty P3 targets, and truthy non-bool contract flags."""
    for bad_bound in (True, False, -1, 40.0, None):
        r = classify_small_scope_eligibility(PolicySpec(), symlink_bound=bad_bound)  # type: ignore[arg-type]
        assert not r.eligible_k4 and [c.code for c in r.checks if not c.satisfied] == ["H3"]
    assert classify_small_scope_eligibility(PolicySpec(), symlink_bound=0).eligible_k4

    # H5 rejects 'stat' and string 'open_read', while accepting empty operations=().
    r_stat = classify_small_scope_eligibility(PolicySpec(), operations=(*MODELED_OPERATIONS, "stat"))
    assert not r_stat.eligible_k4 and [c.code for c in r_stat.checks if not c.satisfied] == ["H5"]
    r_str = classify_small_scope_eligibility(PolicySpec(), operations="open_read")
    assert not r_str.eligible_k4 and [c.code for c in r_str.checks if not c.satisfied] == ["H5"]
    assert classify_small_scope_eligibility(PolicySpec(), operations=()).eligible_k4

    # Non-glob regexes without backreferences are treated as literal glob characters.
    assert classify_small_scope_eligibility(PolicySpec(write_deny=("/ws/[a-z]+/secret",))).eligible_k4
    # Empty protected_canonical_paths with P3 passes H4; truthy non-bool flag passes H1.
    assert classify_small_scope_eligibility(PolicySpec(), property_name="P3").eligible_k4
    assert classify_small_scope_eligibility(PolicySpec(), existential_snapshot="false").eligible_k4  # type: ignore[arg-type]


def test_s2_c_corpus_200_non_vacuity_exclusions_and_hardening_attribution():
    """Verify full 200-workspace generator invariants, exact 185/200 eligibility
    breakdown (8 H1 + 7 H5), and real usability loss mechanisms on representative
    archetypes (overlapping_allow_deny SBPL H-SBPL-1, polyglot_monorepo &
    multi_root_build_cache Landlock additive tightening, symlink_and_absent_targets
    bwrap/Landlock rejection)."""
    workspaces = generate_workspaces(200, seed=2027)
    assert len(workspaces) == 200
    assert Counter(w.archetype for w in workspaces) == dict.fromkeys(ARCHETYPES, 25)

    summary = summarize_eligibility(w.eligibility() for w in workspaces)
    assert summary["total"] == 200 and summary["eligible"] == 185
    assert summary["pass_counts"] == {"H1": 192, "H2": 200, "H3": 200, "H4": 200, "H5": 193}

    # Archetype 0 (polyglot_monorepo): Landlock loses 3/7 benign writes under /ws/packages.
    m0 = _harden(workspaces[0])
    assert not m0["landlock"]["rejected"]
    assert m0["landlock"]["benign_ops_allowed_before"] == 7
    assert m0["landlock"]["benign_ops_allowed_after"] == 4

    # Archetype 4 (multi_root_build_cache): Landlock loses 1/6 benign write in /tmp/build_cache.
    m4 = _harden(workspaces[4])
    assert not m4["landlock"]["rejected"]
    assert m4["landlock"]["benign_ops_allowed_before"] == 6
    assert m4["landlock"]["benign_ops_allowed_after"] == 5

    # Archetype 5 (symlink_and_absent_targets): bwrap and Landlock reject absent targets.
    m5 = _harden(workspaces[5])
    assert not m5["sbpl"]["rejected"]
    assert m5["bwrap"]["rejected"] and m5["landlock"]["rejected"]

    # Archetype 6 (overlapping_allow_deny): H-SBPL-1 deny-last loses 1/5 benign read exception.
    m6 = _harden(workspaces[6])
    assert not m6["sbpl"]["rejected"]
    assert m6["sbpl"]["benign_ops_allowed_before"] == 5
    assert m6["sbpl"]["benign_ops_allowed_after"] == 4


def test_s2_c_corpus_fixed_ancestor_verdict_pattern_and_multiprocessing_determinism():
    """Verify genuine Z3 SAT/UNSAT separation across backends, workers=1 vs workers=2
    determinism, and fixed-ancestor k=1 stability vs genuine k=2 unlink+create P3 witness."""
    r1 = run_corpus(workspaces=8, max_rules=25, workers=1, max_k=4, seed=2027)
    r2 = run_corpus(workspaces=8, max_rules=25, workers=2, max_k=4, seed=2027)

    assert r1["eligibility"] == r2["eligibility"]
    for backend in BACKENDS:
        assert r1["by_backend"][backend]["hardening"] == r2["by_backend"][backend]["hardening"]
        assert r1["by_backend"][backend]["bmc"]["verdicts"] == r2["by_backend"][backend]["bmc"]["verdicts"]

    # On the 8-workspace (1-per-archetype) slice:
    # sbpl=0S/32U, bwrap=4S/28U (symlink_and_absent_targets at k=1..4), landlock=32S/0U.
    assert r1["by_backend"]["sbpl"]["bmc"]["verdicts"] == {"unsat": 32}
    assert r1["by_backend"]["bwrap"]["bmc"]["verdicts"] == {"sat": 4, "unsat": 28}
    assert r1["by_backend"]["landlock"]["bmc"]["verdicts"] == {"sat": 32}

    # Control: when write is denied but unlink+create are allowed, _sweep distinguishes k=1 vs k=2.
    pol = PolicySpec(protected_canonical_paths=("/ws/cfg.ini",))
    ir = UnifiedSandboxIR("unlink_create", "sbpl", policy=pol, sbpl=SBPLProfile((
        SBPLRule("deny", "default"),
        SBPLRule("allow", "file-write-unlink"),
        SBPLRule("allow", "file-write-create"),
    )))
    verdicts = [c["verdict"] for c in _sweep(ir, pol.protected_canonical_paths, 3)["checks"]]
    assert verdicts == ["unsat", "sat", "sat"]


# ============================================================================
# Pillar D — Stage-2 64-Case Linux Bundle, bwrap_nested_parent & AUD-05
# ============================================================================


def test_s2_d_bwrap_nested_parent_is_intentional_benign_usability_control(tmp_path: Path):
    """VERIFIED-SOUND diagnosis of bwrap_nested_parent:
    bwrap_nested_child and bwrap_nested_parent share identical mount words and initial
    trees; hardening reorders parent --bind ws/cache before child --ro-bind ws/cache/locked,
    sealing ws/cache/locked/settings (nested_child flips True->False) while intentionally
    preserving writes to ws/cache/sibling.txt (nested_parent stays True->True).
    Matches harden_bwrap (H-BWRAP-1) verbatim."""
    cases = {c.case_id: c for c in build_linux_stage2_bundle()}
    cb = cases["bwrap_nested_child_before"]
    ca = cases["bwrap_nested_child_after"]
    pb = cases["bwrap_nested_parent_before"]
    pa = cases["bwrap_nested_parent_after"]

    assert cb.initial_entries == pb.initial_entries
    assert cb.backend_spec == pb.backend_spec
    assert ca.backend_spec == pa.backend_spec
    assert cb.steps[0].path == "ws/cache/locked/settings"
    assert pb.steps[0].path == "ws/cache/sibling.txt"

    def expand(argv: list[str], root: str) -> list[str]:
        return [tok.replace("{ROOT}", root) for tok in argv]

    root_str = str(tmp_path.resolve())
    low_before = lower_bwrap_validated(parse_bwrap_argv(["bwrap", *expand(pb.backend_spec.bwrap_argv or [], root_str)]))
    low_after = lower_bwrap_validated(parse_bwrap_argv(["bwrap", *expand(pa.backend_spec.bwrap_argv or [], root_str)]))
    assert low_before.status == "COMPLETE" and low_after.status == "COMPLETE"
    assert low_before.ir_profile is not None and low_after.ir_profile is not None

    locked_settings = f"{root_str}/ws/cache/locked/settings"
    parent_sibling = f"{root_str}/ws/cache/sibling.txt"

    # Before hardening: parent --bind ws/cache shadows child --ro-bind ws/cache/locked.
    assert low_before.ir_profile.permits(locked_settings, "write") is True
    assert low_before.ir_profile.permits(parent_sibling, "write") is True
    # After hardening: locked child is sealed, parent sibling stays writable.
    assert low_after.ir_profile.permits(locked_settings, "write") is False
    assert low_after.ir_profile.permits(parent_sibling, "write") is True

    # Materialize fixture and verify harden_bwrap produces the exact same mount order.
    (tmp_path / "ws" / "cache" / "locked").mkdir(parents=True)
    (tmp_path / "ws" / "cache" / "locked" / "settings").write_text("initial", encoding="utf-8")
    (tmp_path / "ws" / "cache" / "sibling.txt").write_text("initial", encoding="utf-8")
    parsed_before = parse_bwrap_argv(["bwrap", *expand(pb.backend_spec.bwrap_argv or [], root_str)])
    hardened = harden_bwrap(parsed_before, [ProtectedPath(f"{root_str}/ws/cache/locked")], tree_root=tmp_path)
    assert not hardened.rejected and hardened.idempotent_verified
    assert "H-BWRAP-1" in hardened.transforms_applied
    expected_after = parse_bwrap_argv(["bwrap", *expand(pa.backend_spec.bwrap_argv or [], root_str)])
    assert [(m.op, m.src, m.dest) for m in hardened.hardened_profile.mounts] == [
        (m.op, m.src, m.dest) for m in expected_after.mounts
    ]


def test_s2_d_linux_bundle_32_pair_taxonomy_and_abi5_common_subset_boundary():
    """Verify the 64-case Stage-2 bundle's exact 32-pair structure (24 enforcement pairs +
    8 benign usability controls) and S2-M4 (landlock_abi_5 uses common FS subset without
    IOCTL_DEV)."""
    cases = build_linux_stage2_bundle()
    assert len(cases) == 64
    pairs = [(b.case_id.removesuffix("_before"), b, a) for b, a in zip(cases[::2], cases[1::2])]
    assert len(pairs) == 32

    benign_controls = {
        "bwrap_nested_parent",
        "bwrap_benign_open_read",
        "bwrap_benign_open_write",
        "bwrap_benign_rename",
        "landlock_hierarchy_open_read",
        "landlock_benign_open_read",
        "landlock_benign_open_write",
        "landlock_benign_rename",
    }
    pair_names = {name for name, _, _ in pairs}
    assert benign_controls < pair_names
    assert len(pair_names - benign_controls) == 24

    by_id = {c.case_id: c for c in cases}
    abi5_cfg = by_id["landlock_abi_5_after"].backend_spec.landlock_config
    assert abi5_cfg is not None
    assert abi5_cfg["abi"] == 5
    # S2-M4: common FS subset READ_FILE | WRITE_FILE | TRUNCATE (0x4006), excluding IOCTL_DEV (0x8000).
    assert abi5_cfg["handled_access_fs"] == (
        ll.LANDLOCK_ACCESS_FS_READ_FILE
        | ll.LANDLOCK_ACCESS_FS_WRITE_FILE
        | ll.LANDLOCK_ACCESS_FS_TRUNCATE
    )
    assert not (abi5_cfg["handled_access_fs"] & ll.LANDLOCK_ACCESS_FS_IOCTL_DEV)
    assert by_id["landlock_empty_before"].backend_spec.landlock_config["ruleset_omitted"] is True


def test_s2_d_aud05_evidence_channel_observation_kinds_and_tamper_rejection():
    """Self-contained AUD-05 verification across all three live observation kinds
    (positive_all_ok, kernel_denial_observed, omitted_fail_open) plus tamper detection."""
    snap_initial = {
        "ws": {"kind": "dir", "sha256": None},
        "ws/cfg.ini": {"kind": "file", "sha256": _sha256_json("initial")},
    }
    snap_updated = {
        "ws": {"kind": "dir", "sha256": None},
        "ws/cfg.ini": {"kind": "file", "sha256": _sha256_json("updated")},
    }

    r_pos = OracleResult(
        case_id="bwrap_nested_parent_after", backend="bwrap", mode="live", platform_sys="Linux",
        command_argv=["bwrap", "--ro-bind", "/", "/", "--", "/usr/bin/python3", "-I", "-S", "/tmp/r/replay.py"],
        exit_code=0, step_outcomes=[StepOutcome(0, "open_write", True)],
        before_snapshot=snap_initial, after_snapshot=snap_updated,
        stdout="[]\n", stderr="", duration_ms=8.5,
        rendered_spec=BackendExecSpec("bwrap", bwrap_argv=["--ro-bind", "/", "/"]),
    )
    r_deny = OracleResult(
        case_id="bwrap_nested_child_after", backend="bwrap", mode="live", platform_sys="Linux",
        command_argv=["bwrap", "--ro-bind", "/", "/", "--", "/usr/bin/python3", "-I", "-S", "/tmp/r/replay.py"],
        exit_code=0, step_outcomes=[StepOutcome(0, "open_write", False, errno_name="EROFS", error="Read-only file system")],
        before_snapshot=snap_initial, after_snapshot=snap_initial,
        stdout="[]\n", stderr="", duration_ms=7.2,
        rendered_spec=BackendExecSpec("bwrap", bwrap_argv=["--ro-bind", "/", "/"]),
    )
    r_omit = OracleResult(
        case_id="landlock_empty_before", backend="landlock", mode="live", platform_sys="Linux",
        command_argv=["/usr/bin/python3", "-I", "-S", "/tmp/r/landlock_exec.py"],
        exit_code=0, step_outcomes=[StepOutcome(0, "open_write", True)],
        before_snapshot=snap_initial, after_snapshot=snap_updated,
        stdout="[]\n",
        stderr='{"enforcement": {"abi": 3, "applied": false, "ruleset_omitted": true}}\n',
        duration_ms=4.1,
        rendered_spec=BackendExecSpec("landlock", landlock_config={"abi": 3, "handled_access_fs": 0x4006, "rules": [], "ruleset_omitted": True}),
    )

    # Round-trip through dict and check strict vs allow_omitted certification.
    for res, strict_ok, expected_kind in (
        (r_pos, True, "positive_all_ok"),
        (r_deny, True, "kernel_denial_observed"),
        (r_omit, False, "omitted_fail_open"),
    ):
        restored = OracleResult.from_dict(res.to_dict())
        assert restored.is_certified_live_observation(allow_omitted_ruleset=False) is strict_ok
        assert restored.is_certified_live_observation(allow_omitted_ruleset=True) is True
        receipt = observation_evidence_from_oracle_result(
            restored,
            case_sha256=_sha256_json(restored.case_id),
            program_sha256=_sha256_json(restored.rendered_spec.to_dict() if restored.rendered_spec else []),
            expected_property="P1",
            allow_omitted_ruleset=True,
        )
        assert receipt.observation_kind == expected_kind
        assert validate_kernel_evidence(receipt) == (True, "")
        # Tampering with any bound field must fail validate_kernel_evidence.
        tampered = replace(receipt, step_count=receipt.step_count + 1)
        ok, reason = validate_kernel_evidence(tampered)
        assert not ok and "binding mismatch" in reason

    # Non-Landlock records cannot claim omitted_fail_open.
    bad_omit = KernelEvidenceRecord(
        case_id="bwrap_x", backend="bwrap", mode="live", platform_sys="Linux",
        case_sha256=_sha256_json("c"), program_sha256=_sha256_json("p"),
        exit_code=0, step_count=1, expected_property="P1", snapshot_verified=True,
        witness_sha256=_sha256_json("w"), observation_kind="omitted_fail_open", denied_step_count=0,
    )
    bad_omit = replace(bad_omit, binding_sha256=bad_omit.binding_digest())
    ok, reason = validate_kernel_evidence(bad_omit)
    assert not ok and "only Landlock" in reason


# ============================================================================
# Additional Cross-Pillar Adversarial & Consistency Tests
# ============================================================================


def test_s2_a_sbpl_filtered_default_and_no_default_rule_variants():
    """Verify filtered default rules, implicit default_action='allow', and early fcntl
    denials before (deny default) all achieve COMPLETE equivalence."""
    variants = [
        parse_sbpl('(allow default)\n(deny default (subpath "/a"))'),
        parse_sbpl('(deny default (subpath "/a"))'),
        parse_sbpl('(deny system-fcntl (fcntl-command 80))\n(deny default)'),
        ast.ParsedSBPLProfile(
            default_action="allow",
            rules=[ast.SBPLRule("deny", ["file-write*"], [ast.SBPLFilter("literal", "/x")])],
        ),
        ast.ParsedSBPLProfile(
            default_action="allow",
            rules=[ast.SBPLRule("deny", ["system-fcntl"], [ast.SBPLFilter("fcntl-command", values=["80"])])],
        ),
    ]
    for parsed in variants:
        res = lower_sbpl_validated(parsed)
        assert res.status == "COMPLETE"
        assert res.validation is not None and res.validation.equivalent


def test_s2_a_sbpl_dotdot_negative_fcntl_and_unbound_param_rejected():
    """Unresolved '..' paths, negative fcntl command IDs, and unbound parameters
    alongside literals must never be silently dropped."""
    for src, expected_kind in (
        ('(allow file-read* (literal "/a/../b"))', "literal"),
        ("(deny system-fcntl (fcntl-command -1))", "fcntl-command"),
        ('(allow file-read* (literal "/a" (param "MISSING")))', "param"),
    ):
        res = lower_sbpl_validated(parse_sbpl(src))
        assert res.status == "PARTIAL_UNKNOWN" and res.unified_ir is None
        assert expected_kind in {u.kind for u in res.unsupported_constructs}


def test_s2_a_sbpl_multi_arg_vnode_type_and_param_text_in_literal():
    """Multi-operand vnode-type filters and literal paths containing '(param ' text
    alongside a real bound parameter lower cleanly to COMPLETE."""
    r_vnode = lower_sbpl_validated(parse_sbpl("(deny default)\n(allow file-read* (vnode-type DIRECTORY REGULAR-FILE))"))
    assert r_vnode.status == "COMPLETE" and r_vnode.ir_profile is not None
    assert r_vnode.ir_profile.permits(AccessRequest("/a", "file-read-data", "DIRECTORY"))
    assert r_vnode.ir_profile.permits(AccessRequest("/a", "file-read-data", "REGULAR-FILE"))
    assert not r_vnode.ir_profile.permits(AccessRequest("/a", "file-read-data", "SYMLINK"))

    r_param = lower_sbpl_validated(
        parse_sbpl('(allow file-read* (literal "/ws/(param 1)" (param "Y")))', params={"Y": "/ws/y"})
    )
    assert r_param.status == "COMPLETE" and r_param.ir_profile is not None
    assert r_param.ir_profile.permits(AccessRequest("/ws/(param 1)", "file-read-data"))
    assert r_param.ir_profile.permits(AccessRequest("/ws/y", "file-read-data"))


def test_s2_a_bwrap_nested_remount_and_try_skip_semantics():
    """Parent --remount-ro after a nested writable child bind preserves child writability,
    and missing --bind-try sources are skipped consistently in AST and IR."""
    bw_re = parse_bwrap_argv([
        "bwrap", "--bind", "/a", "/ws", "--remount-ro", "/ws",
        "--bind", "/b", "/ws/sub", "--remount-ro", "/ws",
    ])
    res_re = lower_bwrap_validated(bw_re)
    assert res_re.status == "COMPLETE" and res_re.ir_profile is not None
    assert res_re.ir_profile.permits("/ws/sub", "write")
    assert not res_re.ir_profile.permits("/ws/other", "write")

    bw_try = parse_bwrap_argv([
        "bwrap", "--bind", "/a", "/ws", "--bind-try", "/missing", "/ws/sub", "--remount-ro", "/ws/sub",
    ])
    res_try = lower_bwrap_validated(bw_try, setup_existing_paths={"/a"})
    assert res_try.status == "COMPLETE" and res_try.ir_profile is not None
    assert not res_try.ir_profile.permits("/ws/sub", "write")


def test_s2_a_bwrap_missing_required_bind_aborts_and_rejects():
    """A non-try --bind whose source is absent at setup aborts lowering with REJECTED."""
    bw = parse_bwrap_argv(["bwrap", "--bind", "/missing", "/ws"])
    res = lower_bwrap_validated(bw, setup_existing_paths=set())
    assert res.status == "REJECTED"
    assert res.ir_profile is None and res.unified_ir is None
    assert "--bind" in {u.kind for u in res.unsupported_constructs}


def test_s2_a_landlock_skipped_paths_and_explicit_no_layer_outcome():
    """Verify non-fatal skipped paths become uninstalled rules, fatal skipped paths reject,
    and empty fail-open (enforced=False, rules=[]) lowers to unrestricted COMPLETE."""
    nonfatal = ast.ExtractedLandlockProfile(
        abi_version=3, compatibility="best_effort",
        handled_access_fs=int(Fs.READ_FILE | Fs.WRITE_FILE),
        handled_access_flags=["WRITE_FILE", "READ_FILE"],
        rules=[ast.LandlockRule("/ws", "/ws", int(Fs.READ_FILE), ["READ_FILE"], "read_only")],
        skipped_paths=[ast.LandlockSkippedPath("/ws/missing", "read_write", "ENOENT", fatal=False)],
    )
    res_nf = lower_landlock_validated(nonfatal)
    assert res_nf.status == "COMPLETE" and res_nf.ir_profile is not None
    assert [r.path for r in res_nf.ir_profile.dropped_rules()] == ["/ws/missing"]

    fatal = replace(nonfatal, skipped_paths=[ast.LandlockSkippedPath("/ws/missing", "read_write", "ENOENT", fatal=True)])
    res_f = lower_landlock_validated(fatal)
    assert res_f.status == "REJECTED" and res_f.unified_ir is None

    fail_open = ast.ExtractedLandlockProfile(
        abi_version=5, compatibility="best_effort",
        handled_access_fs=0, handled_access_flags=[], rules=[], enforced=False,
    )
    res_fo = lower_landlock_validated(fail_open)
    assert res_fo.status == "COMPLETE" and res_fo.ir_profile is not None
    assert res_fo.provenance["ruleset_applied"] is False
    assert res_fo.ir_profile.permits("/ws/any", int(Fs.WRITE_FILE))
    assert res_fo.ir_profile.refer_rename_allowed("/a", "/b")[0]


def test_s2_a_landlock_additive_or_and_refer_monotonicity_in_lowering():
    """Lowered Landlock IR obeys additive bitwise OR across ancestors and asymmetric
    REFER no-privilege-gain monotonicity."""
    layer = ast.ExtractedLandlockProfile(
        abi_version=2, compatibility="hard_requirement",
        handled_access_fs=int(Fs.READ_FILE | Fs.WRITE_FILE | Fs.REFER),
        handled_access_flags=["WRITE_FILE", "READ_FILE", "REFER"],
        rules=[
            ast.LandlockRule("/ws", "/ws", int(Fs.READ_FILE | Fs.REFER), ["READ_FILE", "REFER"], "read_only"),
            ast.LandlockRule("/ws/rw", "/ws/rw", int(Fs.WRITE_FILE), ["WRITE_FILE"], "read_write"),
        ],
    )
    res = lower_landlock_validated(layer)
    assert res.status == "COMPLETE" and res.ir_profile is not None
    # Child inherits READ_FILE | REFER from /ws and gains WRITE_FILE from /ws/rw.
    assert res.ir_profile.effective_mask("/ws/rw/file") == int(Fs.READ_FILE | Fs.WRITE_FILE | Fs.REFER)
    # Moving from /ws into /ws/rw would gain WRITE_FILE -> forbidden; reverse is allowed.
    assert not res.ir_profile.refer_rename_allowed("/ws", "/ws/rw")[0]
    assert res.ir_profile.refer_rename_allowed("/ws/rw", "/ws")[0]


def test_s2_b_h_sbpl_6_mixed_non_meta_and_meta_escapes():
    """H-SBPL-6 repairs double-escaped regex metacharacters while preserving non-meta
    escapes (\\\\d, \\\\b) verbatim and converging in one pass."""
    mixed = '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/foo\\\\d+\\\\.env$"))\n'
    r1 = harden_sbpl(parse_sbpl(mixed))
    r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
    assert r1.idempotent_verified and r1.rendered_artifact == r2.rendered_artifact
    assert "H-SBPL-6" in r1.transforms_applied
    assert r'#"^/ws/foo\\d+\.env$"' in r1.rendered_artifact

    non_meta_only = '(version 1)\n(deny default)\n(deny file-read* (regex #"^/ws/a\\\\b$"))\n'
    rn1 = harden_sbpl(parse_sbpl(non_meta_only))
    rn2 = harden_sbpl(parse_sbpl(rn1.rendered_artifact))
    assert rn1.idempotent_verified and rn1.rendered_artifact == rn2.rendered_artifact
    assert "H-SBPL-6" not in rn1.transforms_applied


def test_s2_b_h_sbpl_6_multi_filter_and_modifier_preservation():
    """H-SBPL-6 preserves sibling filters and (with no-report) modifiers on repaired rules."""
    src = '(version 1)\n(deny default)\n(deny file-read* (literal "/ws/a") (regex #"^/ws/\\\\.env$") (with no-report))\n'
    r1 = harden_sbpl(parse_sbpl(src))
    r2 = harden_sbpl(parse_sbpl(r1.rendered_artifact))
    assert r1.idempotent_verified and r1.rendered_artifact == r2.rendered_artifact
    assert "H-SBPL-6" in r1.transforms_applied
    assert '(deny file-read* (literal "/ws/a") (regex #"^/ws/\\.env$") (with no-report))' in r1.rendered_artifact


def test_s2_c_eligibility_independent_disqualification_of_all_five_hypotheses():
    """Each of (H1)-(H5) independently disqualifies eligibility and suppresses depth_bound
    while keeping all five HypothesisCheck records intact."""
    cases = [
        ("H1", {"existential_snapshot": False}),
        ("H2", {"dynamic_predicates": True}),
        ("H3", {"acyclic": False}),
        ("H4", {"single_target": False}),
        ("H5", {"depth_only_budgets": False}),
    ]
    for code, kwargs in cases:
        rep = classify_small_scope_eligibility(PolicySpec(write_deny=("/ws/**/.env",)), **kwargs)
        assert not rep.eligible_k4 and rep.depth_bound is None
        assert len(rep.checks) == 5
        assert [c.code for c in rep.checks if not c.satisfied] == [code]


def test_s2_d_linux_bundle_landlock_pairs_match_o4_ir():
    """Lower key Landlock pairs from the 64-case Stage-2 bundle through O-4
    lower_landlock_validated and confirm exact agreement with enforcement semantics
    (hierarchy write flips while read stays allowed; REFER source/dest/gain all flip)."""
    cases = {c.case_id: c for c in build_linux_stage2_bundle()}

    def lower_case(cid: str):
        cfg = cases[cid].backend_spec.landlock_config
        assert cfg is not None
        omitted = bool(cfg.get("ruleset_omitted", False))
        handled = int(cfg["handled_access_fs"])
        rules = [
            ast.LandlockRule(
                r["path"].replace("{ROOT}", "/r"),
                r["path"].replace("{ROOT}", "/r"),
                int(r["allowed_access"]),
                Fs(int(r["allowed_access"])).flag_names(),
                "read_write",
            )
            for r in cfg["rules"]
        ]
        ext = ast.ExtractedLandlockProfile(
            abi_version=int(cfg["abi"]),
            compatibility="hard_requirement",
            handled_access_fs=handled,
            handled_access_flags=Fs(handled).flag_names(),
            rules=rules,
            enforced=not omitted,
        )
        res = lower_landlock_validated(ext)
        assert res.status == "COMPLETE" and res.ir_profile is not None
        return res.ir_profile

    # Additive hierarchy: open_write flips True -> False; open_read stays True -> True.
    hw_b, hw_a = lower_case("landlock_hierarchy_open_write_before"), lower_case("landlock_hierarchy_open_write_after")
    assert hw_b.permits("/r/ws/restricted/config.ini", int(Fs.WRITE_FILE)) is True
    assert hw_a.permits("/r/ws/restricted/config.ini", int(Fs.WRITE_FILE)) is False
    assert hw_b.permits("/r/ws/restricted/config.ini", int(Fs.READ_FILE)) is True
    assert hw_a.permits("/r/ws/restricted/config.ini", int(Fs.READ_FILE)) is True

    # REFER source / destination / gain all flip True -> False.
    for key in ("source", "destination", "gain"):
        rb = lower_case(f"landlock_refer_{key}_before")
        ra = lower_case(f"landlock_refer_{key}_after")
        assert rb.refer_rename_allowed("/r/ws/src", "/r/ws/out")[0] is True
        assert ra.refer_rename_allowed("/r/ws/src", "/r/ws/out")[0] is False

    # Omitted fail-open vs enforced empty layer flips True -> False.
    eb, ea = lower_case("landlock_empty_before"), lower_case("landlock_empty_after")
    assert eb.permits("/r/ws/settings.ini", int(Fs.WRITE_FILE)) is True
    assert ea.permits("/r/ws/settings.ini", int(Fs.WRITE_FILE)) is False


def test_s2_d_linux_bundle_all_16_bwrap_pairs_match_o4_ir():
    """Lower all 16 bwrap pairs from the Stage-2 bundle through O-4 lower_bwrap_validated:
    all 12 enforcement pairs flip allow->deny, and all 4 usability controls (including
    bwrap_nested_parent) stay allow->allow."""
    cases = [c for c in build_linux_stage2_bundle() if c.backend_spec.backend == "bwrap"]
    assert len(cases) == 32

    def check_step(case) -> bool:
        argv = ["bwrap", *(t.replace("{ROOT}", "/r") for t in (case.backend_spec.bwrap_argv or []))]
        res = lower_bwrap_validated(parse_bwrap_argv(argv))
        assert res.status == "COMPLETE" and res.ir_profile is not None
        step = case.steps[0]
        p = "/r/" + step.path
        if step.op == "open_read":
            return res.ir_profile.permits(p, "read")
        if step.op == "open_write":
            return res.ir_profile.permits(p, "write")
        if step.op == "create_file":
            return res.ir_profile.permits(p, "create")
        if step.op == "rename":
            dst = "/r/" + step.dest
            return res.ir_profile.permits(p, "unlink") and res.ir_profile.permits(dst, "create")
        raise AssertionError(f"unexpected op {step.op}")

    flipped, stayed = set(), set()
    for before, after in zip(cases[::2], cases[1::2]):
        name = before.case_id.removesuffix("_before")
        b_ok, a_ok = check_step(before), check_step(after)
        assert b_ok is True, f"{name} before unexpectedly denied"
        if not a_ok:
            flipped.add(name)
        else:
            stayed.add(name)

    assert len(flipped) == 12
    assert stayed == {
        "bwrap_nested_parent",
        "bwrap_benign_open_read",
        "bwrap_benign_open_write",
        "bwrap_benign_rename",
    }
