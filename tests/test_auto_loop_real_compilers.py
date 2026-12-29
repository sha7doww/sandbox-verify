"""Tests for ``auto_loop_cli`` real-compiler integration, audited projections, and bundles.

Every test runs strictly offline: zero invocations of ``/usr/bin/sandbox-exec``,
``bwrap``, ``ssh``, or any kernel sandbox.  All oracle bundle checks use
``mode="dry_run"`` and ``mode="unconfined_check"`` only.

Tests requiring pinned upstream repositories under ``targets/`` skip cleanly
when ``targets/`` is absent (as in anonymous release exports), while all
projection-audit, synthetic-adapter, injected-runner, and hygiene tests run
unconditionally.
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import re
import tempfile

import pytest
import z3.z3 as _z3_internal

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.auto_loop import (
    FixtureRoots,
    MaterializedPolicy,
    required_fixture_paths,
    run_auto_loop,
)
import sandbox_verify.auto_loop_cli as auto_loop_cli
from sandbox_verify.auto_loop_cli import (
    AdapterCapture,
    AutoPolicySpecEntry,
    _is_darwin_user_tempdir,
    _portable_staging_tempdir,
    _templatize_bwrap_argv,
    _templatize_sbpl_text,
    build_declarative_policy_portfolio,
    export_auto_loop_artifacts,
    main as cli_main,
    make_codex_adapter,
    make_openshell_adapter,
    project_filesystem_sbpl,
    project_fixture_bwrap,
    render_auto_loop_markdown,
    render_auto_loop_tex,
    resolve_targets_root,
    run_portfolio,
)
from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLRule,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl
from sandbox_verify.harden import render_sbpl
from sandbox_verify.ir.lowering import lower_bwrap_validated, lower_sbpl_validated
from sandbox_verify.ir.policy import PolicySpec, path_parent
from sandbox_verify.oracle.live_cli import load_case_bundle
from sandbox_verify.oracle.live_executor import execute_batch, execute_oracle_case, summarize_results

TARGETS_ROOT = resolve_targets_root()
HAS_REAL_TARGETS = (
    TARGETS_ROOT is not None
    and (TARGETS_ROOT / "sandbox-runtime" / "dist" / "sandbox" / "macos-sandbox-utils.js").is_file()
    and (TARGETS_ROOT / "gemini-cli").is_dir()
    and (TARGETS_ROOT / "codex").is_dir()
    and (TARGETS_ROOT / "openshell").is_dir()
)
HAS_GEMINI_NODE_BUILD = (
    TARGETS_ROOT is not None
    and (TARGETS_ROOT / ".build" / "gemini-cli" / "sandbox" / "macos" / "seatbeltArgsBuilder.js").is_file()
)

_OS_GLOBAL_BWRAP_SOURCES = frozenset({"/", "/dev/null"})


@pytest.fixture(scope="module", autouse=True)
def _reset_z3_main_ctx_on_teardown():
    """Release Z3's shared global context after this module finishes.

    Running the full 19-policy portfolio allocates tens of thousands of Z3 AST
    nodes in ``z3.main_ctx()``; resetting the global context at module teardown
    reclaims memory and prevents accumulated AST IDs from shifting tie-breaking
    in subsequent test modules run in the same pytest process.
    """
    yield
    gc.collect()
    _z3_internal._main_ctx = None
    gc.collect()


# ==========================================================================
# Always-run tests (anonymous-export safe -- zero dependency on targets/)
# ==========================================================================


def test_declarative_portfolio_structure_and_zero_handcrafted_artifacts():
    portfolio = build_declarative_policy_portfolio()
    assert len(portfolio) >= 14
    assert len(portfolio) == 21

    entry_ids = [e.entry_id for e in portfolio]
    policy_names = [e.policy.name for e in portfolio]
    assert len(set(entry_ids)) == len(portfolio)
    assert len(set(policy_names)) == len(portfolio)

    agents = {e.agent for e in portfolio}
    backends = {b for e in portfolio for b in e.backends}
    finding_ids = {e.finding_id for e in portfolio}
    assert agents == {"sandbox-runtime", "gemini-cli", "codex", "openshell"}
    assert backends == {"sbpl", "bwrap", "landlock"}

    expected_core = {
        "SRT-1", "SRT-2", "SRT-3", "SRT-5",
        "GEM-1", "GEM-10", "GEM-2", "GEM-3", "GEM-4", "GEM-5", "GEM-6",
        "CDX-1", "CDX-2", "CDX-5",
        "OSH-1", "OSH-2",
    }
    expected_leads = {"SRT-4", "GEM-7", "OSH-3"}
    expected_controls = {"FALSIFIED-1", "CDX-1-BRACE-CONTROL"}
    assert expected_core <= finding_ids
    assert expected_leads <= finding_ids
    assert expected_controls <= finding_ids

    for entry in portfolio:
        assert isinstance(entry.policy, PolicySpec)
        assert not hasattr(entry, "world")
        assert not hasattr(entry, "steps")


def test_project_filesystem_sbpl_records_non_fs_and_never_drops_fs_or_fcntl():
    raw_sbpl = """\
(version 1)
(import "system.sb")
(deny default)
(allow process-exec)
(allow process-fork)
(allow mach-lookup (global-name "com.apple.logd"))
(allow sysctl-read (sysctl-name "hw.ncpu"))
(allow ipc-posix-shm* (ipc-posix-name-prefix "com.apple."))
(if (defined? 'TIOCSTI) (deny file-ioctl (ioctl-command 2147578994)))
(allow file-write-data (require-all (path "/dev/null") (vnode-type CHARACTER-DEVICE)))
(allow file-read* file-write* file-ioctl (literal "/dev/ptmx"))
(allow file-read* (extension "com.apple.app-sandbox.read"))
(allow file-read* (subpath "/ws"))
(allow file-write* (subpath "/ws"))
(deny file-read* (regex #"^/ws/(.*/)?\\.env$"))
(deny file-write-unlink (require-all (vnode-type DIRECTORY) (literal "/ws/sub")))
(deny system-fcntl (fcntl-command 80 110))
"""
    parsed = parse_sbpl(raw_sbpl)
    proj = project_filesystem_sbpl(parsed)

    assert proj.dropped_filesystem_rules == ()
    assert proj.total_rule_count == len(parsed.rules)
    assert len(proj.projected_out_imports) == 1
    assert proj.projected_out_imports[0].kind == "system_import"
    assert proj.projected.imports == []

    # Non-FS rules + character-device allow + ungranted extension allow recorded.
    out_kinds = {item.kind for item in proj.projected_out_rules}
    assert "non_fs_rule" in out_kinds
    assert "character_device_only_allow" in out_kinds
    assert "ungranted_extension_allow" in out_kinds
    assert len(proj.projected_out_operations) == 1
    assert proj.projected_out_operations[0].operations == ("file-ioctl",)

    # Every filesystem and system-fcntl rule survived intact.
    kept_ops = [tuple(r.operations) for r in proj.projected.rules]
    assert ("default",) in kept_ops
    assert ("file-read*", "file-write*") in kept_ops  # from /dev/ptmx mixed rule
    assert ("file-read*",) in kept_ops
    assert ("file-write*",) in kept_ops
    assert ("file-write-unlink",) in kept_ops
    assert ("system-fcntl",) in kept_ops
    assert proj.projected.has_fcntl_deny({80, 110})

    # The projected slice lowers as COMPLETE with zero mismatches.
    lowered = lower_sbpl_validated(proj.projected)
    assert lowered.status == "COMPLETE"
    assert lowered.unsupported_constructs == ()
    assert lowered.validation is not None and lowered.validation.equivalent


def test_project_filesystem_sbpl_preserves_unsupported_fs_constructs_honestly():
    # Unbound (param ...) inside a filesystem deny rule MUST stay -> PARTIAL_UNKNOWN.
    unbound_profile = parse_sbpl(
        '(version 1)\n(deny default)\n(allow file-read* (subpath "/ws"))\n'
        '(deny file-write* (literal (param "UNBOUND_SECRET")))\n'
    )
    proj_unbound = project_filesystem_sbpl(unbound_profile)
    assert proj_unbound.dropped_filesystem_rules == ()
    assert lower_sbpl_validated(proj_unbound.projected).status == "PARTIAL_UNKNOWN"

    # Conditional (if ...) guarding a filesystem rule MUST stay -> PARTIAL_UNKNOWN.
    cond_fs = parse_sbpl(
        '(version 1)\n(deny default)\n'
        '(if (defined? \'CUSTOM_FLAG) (deny file-write* (subpath "/ws/vault")))\n'
    )
    proj_cond = project_filesystem_sbpl(cond_fs)
    assert proj_cond.dropped_filesystem_rules == ()
    assert lower_sbpl_validated(proj_cond.projected).status == "PARTIAL_UNKNOWN"

    # Non-system custom import MUST stay -> PARTIAL_UNKNOWN.
    custom_imp = parse_sbpl(
        '(version 1)\n(import "vendor-custom.sb")\n(deny default)\n'
    )
    proj_imp = project_filesystem_sbpl(custom_imp)
    assert proj_imp.projected.imports == ["vendor-custom.sb"]
    assert lower_sbpl_validated(proj_imp.projected).status == "PARTIAL_UNKNOWN"


def test_synthetic_adapter_portfolio_and_artifact_export_without_targets(tmp_path):
    """Run the full CLI pipeline with synthetic adapters (works in anonymous exports)."""

    def _sbpl(rules: list[SBPLRule]) -> ParsedSBPLProfile:
        return parse_sbpl(render_sbpl(ParsedSBPLProfile(version=1, rules=rules)))

    def synth_sbpl(policy: PolicySpec, info) -> ParsedSBPLProfile:
        rules = [
            SBPLRule("deny", ["default"]),
            SBPLRule("allow", ["file-read*"], [SBPLFilter("subpath", "/")]),
            *[
                SBPLRule("allow", ["file*"], [SBPLFilter("subpath", root)])
                for root in policy.writable_roots()
            ],
        ]
        for target in policy.protected_canonical_paths:
            base = path_parent(target)
            rules.append(SBPLRule("deny", ["file-write*"], [SBPLFilter("subpath", base)]))
            rules.append(SBPLRule("deny", ["file-write-unlink"], [SBPLFilter("literal", base)]))
        return _sbpl(rules)

    def synth_bwrap(policy: PolicySpec, info):
        argv: list[str] = []
        for root in policy.writable_roots():
            argv.extend(["--bind", root, root])
        return parse_bwrap_argv(argv)

    def synth_landlock(policy: PolicySpec, info) -> ExtractedLandlockProfile:
        abi = 3
        handled = AccessFs.from_all(abi)
        ro = AccessFs.from_read(abi)
        rw = AccessFs.from_all(abi)
        rules = [
            LandlockRule(
                policy.workspace_root,
                policy.workspace_root,
                int(rw),
                rw.flag_names(),
                "read_write",
                target_kind="directory",
                order=0,
            ),
            *[
                LandlockRule(
                    r, r, int(rw), rw.flag_names(), "read_write", target_kind="directory", order=i + 1
                )
                for i, r in enumerate(policy.extra_writable_roots)
            ],
        ]
        for pat in policy.write_deny:
            target = pat.removeprefix("subpath:")
            rules.append(
                LandlockRule(
                    target, target, int(ro), ro.flag_names(), "read_only", target_kind="directory", order=len(rules)
                )
            )
        return ExtractedLandlockProfile(
            abi_version=abi,
            compatibility="hard_requirement",
            handled_access_fs=int(handled),
            handled_access_flags=handled.flag_names(),
            rules=rules,
            enforced=True,
        )

    entries = [
        AutoPolicySpecEntry(
            entry_id="synth_sbpl_pin",
            finding_id="SYNTH-1",
            agent="sandbox-runtime",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="synth-sbpl",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("**/hooks/**",),
                protected_canonical_paths=("/ws/sub/hooks/item",),
            ),
            description="Synthetic SBPL partial-pin test.",
            properties=("P1", "P3"),
            case_property="P3",
        ),
        AutoPolicySpecEntry(
            entry_id="synth_bwrap_mask",
            finding_id="SYNTH-2",
            agent="gemini-cli",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="synth-bwrap",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("subpath:/ws/vault",),
                protected_canonical_paths=("/ws/vault/item",),
            ),
            description="Synthetic bwrap missing mask test.",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="synth_ll_carveout",
            finding_id="SYNTH-3",
            agent="openshell",
            backends=("landlock",),
            mode="single",
            policy=PolicySpec(
                name="synth-landlock",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/ws/**", "/tmp/scratch/**"),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("subpath:/ws/.git",),
                protected_canonical_paths=("/ws/.git/config",),
            ),
            description="Synthetic Landlock carve-out test.",
            properties=("P1", "P3"),
            case_property="P1",
        ),
    ]

    result = run_portfolio(
        entries,
        custom_compilers={
            ("sandbox-runtime", "sbpl"): synth_sbpl,
            ("gemini-cli", "bwrap"): synth_bwrap,
            ("openshell", "landlock"): synth_landlock,
        },
        max_k=4,
    )
    s = result.report["summary"]
    assert s["policies_total"] == 3
    assert s["violations_synthesized"] == 3
    assert s["hardened_unsat"] == 3
    assert s["macos_cases"] == 2
    assert s["linux_cases"] == 4
    assert result.report["hygiene_findings_count"] == 0

    out_dir = tmp_path / "synth-artifacts"
    written = export_auto_loop_artifacts(result, out_dir)
    assert set(written) == {
        "auto-loop-real-report.json",
        "auto-loop-macos-bundle.json",
        "auto-loop-linux-bundle.json",
        "auto-loop-tables.md",
        "auto-loop-tables.tex",
    }

    scanner = HygieneScanner()
    for name, path in written.items():
        assert scanner.scan_file(name, path.read_bytes()) == []

    tex = written["auto-loop-tables.tex"].read_text(encoding="utf-8")
    for macro in (
        r"\newcommand{\AutoLoopPoliciesTotal}{3}",
        r"\newcommand{\AutoLoopViolationsSynthesized}{3}",
        r"\newcommand{\AutoLoopHardenedUnsat}{3}",
        r"\newcommand{\AutoLoopMacosCases}{2}",
        r"\newcommand{\AutoLoopLinuxCases}{4}",
        r"\toprule",
        r"\midrule",
        r"\bottomrule",
    ):
        assert macro in tex

    md = written["auto-loop-tables.md"].read_text(encoding="utf-8")
    for fid in ("SYNTH-1", "SYNTH-2", "SYNTH-3"):
        assert fid in md

    for bname in ("auto-loop-macos-bundle.json", "auto-loop-linux-bundle.json"):
        cases = load_case_bundle(written[bname])
        for case in cases:
            assert execute_oracle_case(case, mode="dry_run").mode == "dry_run"
            unconf = execute_oracle_case(case, mode="unconfined_check")
            assert unconf.exit_code == 0 and all(o.ok for o in unconf.step_outcomes)
            known = {e.path for e in case.initial_entries} | _OS_GLOBAL_BWRAP_SOURCES
            assert set(required_fixture_paths(case.backend_spec)) <= known


def test_codex_and_openshell_adapters_with_injected_rust_runners():
    """Verify real_rust mode wiring on Codex and OpenShell via injected JSON runners."""

    def fake_codex_runner(request_json: str) -> str:
        req = json.loads(request_json)
        ws = req["cwd"]
        roots = req["writable_roots"]
        params = {f"WRITABLE_ROOT_{i}": r for i, r in enumerate(roots)}
        root_clauses = " ".join(
            f'(subpath (param "WRITABLE_ROOT_{i}"))' for i in range(len(roots))
        )
        profile = "\n".join(
            [
                "(version 1)",
                "(deny default)",
                "(allow process-exec)",
                '(allow mach-lookup (global-name "com.apple.logd"))',
                "(allow file-read*)",
                f"(allow file-write* {root_clauses})",
                f'(deny file-read* (regex #"^{re.escape(ws)}/sub/.*\\.env$"))',
                f'(deny file-write* (regex #"^{re.escape(ws)}/sub/.*\\.env$"))',
                '(deny system-fcntl (fcntl-command 80 110))',
            ]
        )
        return json.dumps(
            {
                "target": "codex",
                "backend": "sbpl",
                "compiler_mode": "injected_codex_dump",
                "profile_text": profile,
                "params": params,
                "seatbelt_args": ["-p", profile],
            }
        )

    def fake_openshell_runner(request_json: str) -> str:
        req = json.loads(request_json)
        fs_pol = req["filesystem_policy"]
        abi = int(req["abi_version"])
        handled = int(AccessFs.from_all(abi))
        ro_mask = int(AccessFs.from_read(abi))
        rules = []
        for idx, p in enumerate(fs_pol["read_write"]):
            rules.append(
                {
                    "configured_path": p,
                    "resolved_path": p,
                    "access_mask": handled,
                    "mode": "read_write",
                    "target_kind": "directory",
                    "order": idx,
                }
            )
        for p in fs_pol["read_only"]:
            rules.append(
                {
                    "configured_path": p,
                    "resolved_path": p,
                    "access_mask": ro_mask,
                    "mode": "read_only",
                    "target_kind": "directory",
                    "order": len(rules),
                }
            )
        return json.dumps(
            {
                "target": "openshell",
                "backend": "landlock",
                "abi_version": abi,
                "compatibility": req["compatibility"],
                "path_open_mode": req["path_open_mode"],
                "ruleset_applied": True,
                "handled_access_fs": handled,
                "rules": rules,
                "skipped_paths": [],
                "outcome": "prepared_not_enforced",
            }
        )

    cdx_cap = AdapterCapture("codex", "sbpl")
    cdx_adapter = make_codex_adapter(
        backend="sbpl",
        execution_mode="real_rust",
        runner=fake_codex_runner,
        use_intra_segment_globstar=True,
        capture=cdx_cap,
    )
    cdx_policy = PolicySpec(
        name="injected-cdx-1",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/scratch",),
        read_baseline=("/**",),
        read_deny=("/ws/sub/**/*.env",),
        write_allow=("/ws/**", "/tmp/scratch/**"),
        write_deny=("/ws/sub/**/*.env",),
        protected_canonical_paths=("/ws/sub/nested/app.env",),
    )
    cdx_res = run_auto_loop(cdx_policy, cdx_adapter, "sbpl", max_k=4)
    assert cdx_cap.compiler_execution_mode == "real_upstream_rust"
    assert cdx_cap.sbpl_projection is not None
    assert cdx_cap.sbpl_projection.dropped_filesystem_rules == ()
    assert cdx_res.status == "violation_hardened" and cdx_res.certified

    osh_cap = AdapterCapture("openshell", "landlock")
    osh_adapter = make_openshell_adapter(
        execution_mode="real_rust",
        runner=fake_openshell_runner,
        capture=osh_cap,
    )
    osh_policy = PolicySpec(
        name="injected-osh-1",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/scratch",),
        read_baseline=("/ws/**", "/tmp/scratch/**"),
        write_allow=("/ws/**", "/tmp/scratch/**"),
        write_deny=("subpath:/ws/.git",),
        protected_canonical_paths=("/ws/.git/config",),
    )
    osh_res = run_auto_loop(osh_policy, osh_adapter, "landlock", max_k=4)
    assert osh_cap.compiler_execution_mode == "real_upstream_rust"
    assert osh_res.status == "violation_hardened" and osh_res.certified


def test_project_fixture_bwrap_normalizes_fd_binds_and_lowers_complete():
    """Real Rust codex-dump --bind-fd/--ro-bind-fd mounts project cleanly and lower COMPLETE."""
    policy = PolicySpec(
        name="cdx-2-fd-binds",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/{secrets,private}/*.env",),
        protected_canonical_paths=("/ws/secrets/prod.env",),
    )
    roots = FixtureRoots.for_policy(policy).with_concrete("/tmp/stage-fd/root")
    ws = roots.concrete_workspace
    git_dir = f"{ws}/.git"
    secrets_dir = f"{ws}/secrets"
    secret_file = f"{secrets_dir}/prod.env"
    benign_file = f"{ws}/main.txt"

    concrete_policy = PolicySpec(
        name=policy.name,
        workspace_root=ws,
        read_baseline=("/**",),
        write_allow=(f"{ws}/**",),
        write_deny=(f"{ws}/{{secrets,private}}/*.env",),
        protected_canonical_paths=(secret_file,),
    )
    info = MaterializedPolicy(
        policy=concrete_policy,
        symbolic_policy=policy,
        roots=roots,
        placeholder_roots={"ROOT": roots.concrete_root, "WS": ws, "TMP": roots.concrete_aux},
        present_paths=(ws, git_dir, secrets_dir, secret_file, benign_file),
        absent_paths=(),
        protected_paths=(secret_file,),
        benign_read_path=benign_file,
        benign_write_paths=(benign_file,),
    )
    parsed = parse_bwrap_argv(
        [
            "bwrap",
            "--new-session",
            "--die-with-parent",
            "--ro-bind",
            "/",
            "/",
            "--dev",
            "/dev",
            "--bind-fd",
            "3",
            ws,
            "--ro-bind-fd",
            "4",
            git_dir,
            "--",
            "/bin/sh",
            "-c",
            "true",
        ]
    )

    proj = project_fixture_bwrap(parsed, info)
    assert [(m.op, m.src, m.dest) for m in proj.projected.mounts] == [
        ("--bind", ws, ws),
        ("--ro-bind", git_dir, git_dir),
    ]
    fd_items = [
        item
        for item in proj.rewritten_mounts
        if item.reason == "fd_bind_projected_to_fixture_path_bind"
    ]
    assert len(fd_items) == 2
    assert all(item.kind == "unmodeled_mount_modifier" for item in fd_items)
    assert len(proj.projected_out_mounts) + len(proj.rewritten_mounts) <= proj.total_mount_count

    lowered = lower_bwrap_validated(
        proj.projected,
        setup_existing_paths=set(info.present_paths),
    )
    assert lowered.status == "COMPLETE"
    assert lowered.unsupported_constructs == ()
    assert lowered.validation is not None and lowered.validation.equivalent


def test_templatize_bwrap_argv_normalizes_fd_binds():
    roots = FixtureRoots("/ws", "/tmp").with_concrete("/tmp/stage-tpl/root")
    ws = roots.concrete_workspace
    raw = ["--bind-fd", "3", ws, "--ro-bind-fd", "4", f"{ws}/.git"]
    assert _templatize_bwrap_argv(raw, roots) == [
        "--bind",
        "{WS}",
        "{WS}",
        "--ro-bind",
        "{WS}/.git",
        "{WS}/.git",
    ]

    # Numeric fd operands on --ro-bind-data normalize identically to /dev/null masks.
    raw_mask = [
        "--perms",
        "000",
        "--ro-bind-data",
        "5",
        f"{ws}/a.env",
        "--ro-bind-data",
        "6",
        f"{ws}/b.env",
    ]
    assert _templatize_bwrap_argv(raw_mask, roots) == [
        "--ro-bind",
        "/dev/null",
        "{WS}/a.env",
        "--ro-bind",
        "/dev/null",
        "{WS}/b.env",
    ]


def test_portable_staging_tempdir_priority_and_darwin_redirect(tmp_path, monkeypatch):
    # 1. Explicit SANDBOX_VERIFY_STAGING_DIR wins over TMPDIR and creates missing dir.
    explicit_stage = tmp_path / "explicit-stage" / "nested"
    monkeypatch.setenv("SANDBOX_VERIFY_STAGING_DIR", str(explicit_stage))
    monkeypatch.setenv("TMPDIR", "/tmp")
    before_tmp = tempfile.tempdir
    with _portable_staging_tempdir():
        assert explicit_stage.is_dir()
        assert tempfile.tempdir == str(explicit_stage.resolve())
    assert tempfile.tempdir == before_tmp

    # 2. Custom non-Darwin-user TMPDIR is honored when SANDBOX_VERIFY_STAGING_DIR is unset.
    monkeypatch.delenv("SANDBOX_VERIFY_STAGING_DIR", raising=False)
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="sv-custom-stage-") as custom_dir:
        monkeypatch.setenv("TMPDIR", custom_dir)
        with _portable_staging_tempdir():
            assert tempfile.tempdir == str(Path(custom_dir).resolve())

    # 3. Default macOS per-user temp TMPDIR still redirects cleanly to /tmp.
    darwin_user_tmp = "/var/" + "folders/ab/cd1234/T"
    private_darwin_tmp = "/private" + darwin_user_tmp
    assert _is_darwin_user_tempdir(darwin_user_tmp) is True
    assert _is_darwin_user_tempdir(private_darwin_tmp + "/") is True
    assert _is_darwin_user_tempdir("/tmp/custom-stage") is False
    assert _is_darwin_user_tempdir("/" + "Users" + "/demo/project/tmp") is False

    real_is_writable = auto_loop_cli._is_writable_dir
    monkeypatch.setattr(
        auto_loop_cli,
        "_is_writable_dir",
        lambda p: True if str(p) in (darwin_user_tmp, private_darwin_tmp) else real_is_writable(p),
    )
    for mac_tmp in (darwin_user_tmp, private_darwin_tmp):
        monkeypatch.setenv("TMPDIR", mac_tmp)
        with _portable_staging_tempdir():
            assert tempfile.tempdir == "/tmp"


def test_custom_user_staging_dir_sanitizes_hygiene_zero_findings():
    """Staging inside a user project directory emits 0 HygieneScanner findings."""
    user_root = "/" + "Users" + "/demo"
    project_tmp = f"{user_root}/sandbox-verify/targets/.build/tmp"
    stage_parent = f"{project_tmp}/auto-loop-xyz123"
    roots = FixtureRoots("/ws", "/tmp").with_concrete(f"{stage_parent}/root")
    ws = roots.concrete_workspace
    aux = roots.concrete_aux

    # Realistic SBPL profile with ancestor unlink pins (both literal & regex-escaped)
    # and upstream static Docker socket rule.
    docker_shared = "/" + "Users" + "/Shared/.docker"
    sbpl_lines = [
        "(version 1)",
        "(deny default)",
        f'(allow file-read* (subpath "{ws}"))',
        f'(allow file-write* (subpath "{ws}"))',
        f'(allow file-write* (subpath "{aux}"))',
        f'(deny file-write-unlink (literal "{roots.concrete_root}"))',
        f'(deny file-write-unlink (literal "{stage_parent}"))',
        f'(deny file-write-unlink (literal "{project_tmp}"))',
        f'(deny file-write-unlink (literal "{user_root}/sandbox-verify/targets/.build"))',
        f'(deny file-write-unlink (literal "{user_root}/sandbox-verify/targets"))',
        f'(deny file-write-unlink (literal "{user_root}/sandbox-verify"))',
        f'(deny file-write-unlink (literal "{user_root}"))',
        '(deny file-write-unlink (literal "/' + 'Users"))',
        f'(deny file-write-unlink (require-all (vnode-type DIRECTORY) (regex #"^{re.escape(project_tmp)}$")))',
        f'(deny file-write-unlink (require-all (vnode-type DIRECTORY) (regex #"^{project_tmp.replace(".", chr(92) + ".")}$")))',
        f'(deny file-read* (regex #"^{re.escape(ws)}/sub/.*\\.env$"))',
        f'(deny file-write* (subpath "{docker_shared}"))',
    ]
    templated_sbpl, rewrites = _templatize_sbpl_text("\n".join(sbpl_lines) + "\n", roots)

    scanner = HygieneScanner()
    assert scanner.scan_file("profile.sb", templated_sbpl.encode("utf-8")) == []
    assert "auto-loop-" not in templated_sbpl
    assert "demo" not in templated_sbpl
    assert "{WS}" in templated_sbpl
    assert "{TMP}" in templated_sbpl
    assert "{ROOT}" in templated_sbpl
    assert rewrites >= 1
    assert parse_sbpl(templated_sbpl).rules

    # Realistic bwrap argv staged inside the same user project tmpdir.
    raw_argv = [
        "bwrap",
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--bind-fd",
        "3",
        ws,
        "--ro-bind-fd",
        "4",
        f"{ws}/.git",
        "--ro-bind",
        f"{project_tmp}/claude-empty-abcd1234",
        f"{ws}/.env",
        "--perms",
        "000",
        "--ro-bind-data",
        "5",
        f"{ws}/secret.cfg",
        "--",
        "/bin/sh",
        "-c",
        "true",
    ]
    templated_argv = _templatize_bwrap_argv(raw_argv, roots)
    assert scanner.scan_file("bwrap.json", json.dumps(templated_argv).encode("utf-8")) == []
    assert "auto-loop-" not in json.dumps(templated_argv)
    assert "demo" not in json.dumps(templated_argv)
    assert templated_argv == [
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--bind",
        "{WS}",
        "{WS}",
        "--ro-bind",
        "{WS}/.git",
        "{WS}/.git",
        "--ro-bind",
        "{TMP}/_empty_dir",
        "{WS}/.env",
        "--ro-bind",
        "/dev/null",
        "{WS}/secret.cfg",
    ]


def test_new_source_and_test_files_are_double_blind_clean():
    repo = Path(__file__).resolve().parents[1]
    scanner = HygieneScanner()
    for rel in (
        "src/sandbox_verify/auto_loop_cli.py",
        "tests/test_auto_loop_real_compilers.py",
    ):
        findings = scanner.scan_file(rel, (repo / rel).read_bytes())
        assert findings == [], f"Hygiene findings in {rel}: {findings}"


# ==========================================================================
# Real upstream compiler tests (skipped cleanly if targets/ is absent)
# ==========================================================================


@pytest.fixture(scope="module")
def real_portfolio_artifacts(tmp_path_factory):
    if not HAS_REAL_TARGETS:
        pytest.skip("Pinned upstream targets/ checkout not present")
    out_dir = tmp_path_factory.mktemp("auto_loop_real")
    portfolio_result = run_portfolio(targets_root=TARGETS_ROOT)
    written = export_auto_loop_artifacts(portfolio_result, out_dir)
    return portfolio_result, out_dir, written


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_real_adapters_execute_upstream_compilers_and_project_cleanly(real_portfolio_artifacts):
    result, _, _ = real_portfolio_artifacts
    report = result.report
    by_id = {p["finding_id"]: p for p in report["policies"]}

    # sandbox-runtime always runs real Node dist/
    assert by_id["SRT-1"]["compiler_execution_mode"] == "real_upstream_node"
    assert by_id["SRT-5"]["compiler_execution_mode"] == "real_upstream_node"

    # gemini-cli runs real compiled Node whenever .build/gemini-cli is present
    if HAS_GEMINI_NODE_BUILD:
        assert by_id["GEM-1"]["compiler_execution_mode"] == "real_upstream_node"
        assert by_id["GEM-3"]["compiler_execution_mode"] == "real_upstream_node"

    # codex & openshell run real_upstream_rust on Linux or python_mirror on Darwin
    assert by_id["CDX-1"]["compiler_execution_mode"] in ("real_upstream_rust", "python_mirror")
    assert by_id["OSH-1"]["compiler_execution_mode"] in ("real_upstream_rust", "python_mirror")

    for p in report["policies"]:
        assert p["lowering_before_status"] == "COMPLETE", f"{p['finding_id']} before not COMPLETE"
        if p["lowering_after_status"] is not None:
            assert p["lowering_after_status"] == "COMPLETE", f"{p['finding_id']} after not COMPLETE"
        for backend, audit in p["projection_audit"].items():
            if audit["kind"] == "sbpl_filesystem_slice":
                assert audit["dropped_filesystem_rules"] == 0, f"{p['finding_id']} dropped FS rule"
                assert audit["projected_out_rules"] > 0, f"{p['finding_id']} expected non-FS rules"


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_real_portfolio_synthesizes_all_19_violations_and_certifies_hardening(
    real_portfolio_artifacts,
):
    result, _, _ = real_portfolio_artifacts
    report = result.report
    summary = report["summary"]
    by_id = {p["finding_id"]: p for p in report["policies"]}

    assert summary["policies_total"] == 21
    assert summary["positive_policies_total"] == 19
    assert summary["violations_synthesized"] == 19
    assert summary["negative_controls_total"] == 2
    assert summary["negative_controls_unsat"] == 2
    assert summary["hardened_unsat"] == 15
    assert summary["hardening_rejected"] == 4
    assert summary["residual_after_hardening"] == 0

    expected_unsat = (
        "SRT-1", "SRT-2", "SRT-3", "SRT-4", "SRT-5",
        "GEM-1", "GEM-10", "GEM-2", "GEM-3", "GEM-4", "GEM-7",
        "CDX-1", "CDX-2", "CDX-5", "OSH-1",
    )
    for fid in expected_unsat:
        row = by_id[fid]
        assert row["raw_status"] == "sat", fid
        assert row["hardened_status"] == "unsat", fid
        assert row["non_vacuous"] is True, fid
        assert row["certified"] is True, fid

    # H-BWRAP-6 ancestor mountpoint pinning closes the k=4 parent-swap bypass
    for fid in ("SRT-4", "GEM-3", "CDX-2"):
        assert "H-BWRAP-6" in by_id[fid]["hardening_transforms"], fid

    # Negative controls must come back UNSAT inside the exact same zero-hardcode loop
    for fid in ("FALSIFIED-1", "CDX-1-BRACE-CONTROL"):
        row = by_id[fid]
        assert row["expected_raw_status"] == "unsat", fid
        assert row["raw_status"] == "unsat", fid
        assert row["synthesized_k"] is None, fid

    # Multi-step relocation, empty-dir creation & fcntl witness shape checks (all Z3-synthesized)
    assert by_id["SRT-1"]["synthesized_k"] == 3
    assert by_id["SRT-1"]["synthesized_ops"][0] == "RENAME"
    assert by_id["SRT-1"]["synthesized_ops"][-1] == "RENAME"
    assert by_id["SRT-2"]["synthesized_k"] == 2
    assert by_id["SRT-2"]["synthesized_ops"] == ["RENAME", "OPEN_READ"]
    assert by_id["SRT-3"]["synthesized_k"] == 1
    assert by_id["SRT-3"]["synthesized_ops"] == ["FCNTL_OP"]
    assert by_id["SRT-5"]["synthesized_k"] == 1
    assert by_id["SRT-5"]["synthesized_ops"] in (["CREATE_FILE"], ["RENAME"])
    assert by_id["GEM-10"]["synthesized_k"] == 1
    assert by_id["CDX-1"]["synthesized_k"] == 2

    # Honest fail-closed rejections on absent/unenforced/widened plans
    for fid in ("GEM-5", "GEM-6", "OSH-2", "OSH-3"):
        row = by_id[fid]
        assert row["raw_status"] == "sat", fid
        assert row["hardening_rejected"] is True, fid
        assert row["loop_status"] == "hardening_rejected", fid


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_real_emitted_macos_bundle_preserves_full_sbpl_and_passes_offline_checks(
    real_portfolio_artifacts,
):
    _, _, written = real_portfolio_artifacts
    cases = load_case_bundle(written["auto-loop-macos-bundle.json"])
    assert len(cases) == 20

    dry_results = execute_batch(cases, mode="dry_run")
    unconf_results = execute_batch(cases, mode="unconfined_check")
    dry_summary = summarize_results(dry_results)
    unconf_summary = summarize_results(unconf_results)

    assert dry_summary["dry_run_count"] == len(cases)
    assert dry_summary["paired_count"] == 9
    assert unconf_summary["pass_count"] == len(cases)
    assert unconf_summary["block_count"] == 0

    for case in cases:
        assert case.backend_spec.backend == "sbpl"
        profile_text = case.backend_spec.sbpl_profile
        assert profile_text is not None
        assert "auto-loop-" not in json.dumps(case.to_dict())

        # Verify full unmodified real runtime rules are retained for sandbox-exec
        parsed = parse_sbpl(profile_text)
        ops = {op for r in parsed.rules for op in r.operations}
        assert "process-exec" in ops
        assert "mach-lookup" in ops
        assert "sysctl-read" in ops
        if case.case_id.endswith("_after"):
            assert parsed.has_fcntl_deny({80, 110})

        # Verify full profile projects cleanly with 0 dropped FS rules -> COMPLETE
        concrete = (
            profile_text.replace("{WS}", "/ws")
            .replace("{TMP}", "/tmp")
            .replace("{ROOT}", "/root")
        )
        proj = project_filesystem_sbpl(parse_sbpl(concrete))
        assert proj.dropped_filesystem_rules == ()
        assert lower_sbpl_validated(proj.projected).status == "COMPLETE"


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_real_emitted_linux_bundle_preserves_full_artifacts_and_zero_enoent(
    real_portfolio_artifacts,
):
    _, _, written = real_portfolio_artifacts
    cases = load_case_bundle(written["auto-loop-linux-bundle.json"])
    assert len(cases) == 20

    backends = {c.backend_spec.backend for c in cases}
    assert backends == {"bwrap", "landlock"}

    dry_results = execute_batch(cases, mode="dry_run")
    unconf_results = execute_batch(cases, mode="unconfined_check")
    dry_summary = summarize_results(dry_results)
    unconf_summary = summarize_results(unconf_results)

    assert dry_summary["dry_run_count"] == len(cases)
    assert dry_summary["paired_count"] == 8
    assert unconf_summary["pass_count"] == len(cases)
    assert unconf_summary["block_count"] == 0

    for case in cases:
        raw = json.dumps(case.to_dict())
        assert "auto-loop-" not in raw
        known = {e.path for e in case.initial_entries} | _OS_GLOBAL_BWRAP_SOURCES
        missing = [p for p in required_fixture_paths(case.backend_spec) if p not in known]
        assert missing == [], f"{case.case_id} missing bind/landlock sources: {missing}"
        if case.backend_spec.backend == "bwrap":
            argv = case.backend_spec.bwrap_argv or []
            assert "--ro-bind" in argv and "/" in argv


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_real_emitted_artifacts_tables_macros_and_hygiene_zero(real_portfolio_artifacts):
    result, _, written = real_portfolio_artifacts
    scanner = HygieneScanner()
    for name, path in written.items():
        findings = scanner.scan_file(name, path.read_bytes())
        assert findings == [], f"Hygiene findings in emitted artifact {name}: {findings}"

    s = result.report["summary"]
    tex = written["auto-loop-tables.tex"].read_text(encoding="utf-8")
    assert f"\\newcommand{{\\AutoLoopPoliciesTotal}}{{{s['policies_total']}}}" in tex
    assert (
        f"\\newcommand{{\\AutoLoopViolationsSynthesized}}{{{s['violations_synthesized']}}}"
        in tex
    )
    assert f"\\newcommand{{\\AutoLoopHardenedUnsat}}{{{s['hardened_unsat']}}}" in tex
    assert f"\\newcommand{{\\AutoLoopMacosCases}}{{{s['macos_cases']}}}" in tex
    assert f"\\newcommand{{\\AutoLoopLinuxCases}}{{{s['linux_cases']}}}" in tex
    assert r"\toprule" in tex and r"\midrule" in tex and r"\bottomrule" in tex

    md = written["auto-loop-tables.md"].read_text(encoding="utf-8")
    for p in result.report["policies"]:
        assert p["finding_id"] in md


@pytest.mark.skipif(not HAS_REAL_TARGETS, reason="Pinned upstream targets/ checkout not present")
def test_cli_entrypoint_smoke_single_entry(tmp_path):
    out_dir = tmp_path / "cli-smoke"
    rc = cli_main(
        [
            "--targets-root",
            str(TARGETS_ROOT),
            "--only",
            "SRT-3",
            "--out-dir",
            str(out_dir),
        ]
    )
    assert rc == 0
    rep = json.loads((out_dir / "auto-loop-real-report.json").read_text(encoding="utf-8"))
    assert rep["summary"]["policies_total"] == 1
    assert rep["summary"]["violations_synthesized"] == 1
    assert rep["summary"]["hardened_unsat"] == 1
    assert rep["hygiene_findings_count"] == 0
    assert HygieneScanner().scan(out_dir) == ()


def test_codex_bwrap_adapter_with_injected_fd_bind_rust_runner():
    """End-to-end CDX-2 run_auto_loop under an injected codex-dump --bind-fd runner."""
    policy = PolicySpec(
        name="injected-cdx-2-fd",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/{secrets,private}/*.env",),
        protected_canonical_paths=("/ws/secrets/prod.env",),
    )

    def fake_codex_bwrap_runner(request_json: str) -> str:
        req = json.loads(request_json)
        cwd = req["cwd"]
        argv = [
            "bwrap",
            "--new-session",
            "--die-with-parent",
            "--ro-bind",
            "/",
            "/",
            "--dev",
            "/dev",
            "--bind-fd",
            "3",
            cwd,
            "--",
            "/bin/sh",
            "-c",
            "true",
        ]
        return json.dumps(
            {
                "target": "codex",
                "backend": "bwrap",
                "compiler_mode": "upstream_linux_sandbox_bwrap_rs",
                "bwrap_argv": argv,
                "expanded_unreadable_globs": [],
            }
        )

    cap = AdapterCapture("codex", "bwrap")
    adapter = make_codex_adapter(
        backend="bwrap",
        execution_mode="real_rust",
        runner=fake_codex_bwrap_runner,
        capture=cap,
    )
    loop_res = run_auto_loop(policy, adapter, "bwrap", max_k=4)
    assert cap.compiler_execution_mode == "real_upstream_rust"
    assert loop_res.before.lowering_status == "COMPLETE"
    assert loop_res.before.status == "sat"
    assert loop_res.before.witness is not None and loop_res.before.witness.k == 1
