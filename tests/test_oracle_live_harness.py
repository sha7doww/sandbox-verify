"""Comprehensive offline & mocked-live tests for the live oracle harness.

NEVER invokes `/usr/bin/sandbox-exec`, `bwrap`, `ssh`, `colima`, or `minds`!
All subprocess execution in this test module is strictly restricted to:
- `mode="dry_run"`
- `mode="unconfined_check"` (local replay script only)
- `mode="live"` with an injected mock `subprocess_runner`
- `landlock_exec --dry-run`
- `landlock_exec --in-process-script` on a `ruleset_omitted` plan (no syscalls)
- `node` for real `targets/sandbox-runtime/dist/` compilation
"""

from __future__ import annotations

import ctypes
import errno
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from types import SimpleNamespace

import pytest

from sandbox_verify.extractors import parse_bwrap_argv, parse_sbpl
from sandbox_verify.oracle import (
    BackendExecSpec,
    InitialEntry,
    OracleCase,
    OracleResult,
    StepOutcome,
    TraceStep,
    materialize_case,
    snapshot_tree,
)
from sandbox_verify.oracle import conformance
from sandbox_verify.oracle import landlock_exec as llexec
from sandbox_verify.oracle import live_cli
from sandbox_verify.oracle import live_executor as lexec

FORBIDDEN_BINARIES = {"sandbox-exec", "bwrap", "ssh", "colima", "minds"}


@pytest.fixture(autouse=True)
def forbid_real_sandbox_binaries(monkeypatch):
    """Hard safety fence: reject any real spawn of OS sandbox or remote binaries."""
    real_popen = subprocess.Popen

    def guarded_popen(argv, *args, **kwargs):
        assert not kwargs.get("shell"), "shell=True is forbidden in oracle tests"
        assert not kwargs.get("executable"), "executable override is forbidden"
        exe = Path(str(argv[0])).name
        assert exe not in FORBIDDEN_BINARIES, f"Forbidden binary attempted: {argv!r}"
        if argv[0] == sys.executable:
            if argv[1:3] == ["-m", "sandbox_verify.oracle.landlock_exec"]:
                assert "--dry-run" in argv, f"landlock_exec live mode forbidden: {argv!r}"
            elif argv[1:3] == ["-m", "sandbox_verify.oracle.live_cli"]:
                if "--mode" in argv:
                    mode_val = argv[argv.index("--mode") + 1]
                    assert mode_val in {"dry_run", "unconfined_check"}, (
                        f"live_cli --mode live forbidden in subprocess test: {argv!r}"
                    )
            else:
                assert argv[1:3] == ["-I", "-S"] and len(argv) == 4
                assert Path(argv[-1]).name == "replay.py"
        else:
            assert exe == "node", f"Unexpected external binary in test: {argv!r}"
        return real_popen(argv, *args, **kwargs)

    monkeypatch.setattr(subprocess, "Popen", guarded_popen)


def _sample_case(**overrides) -> OracleCase:
    base = dict(
        case_id="sample_case",
        description="Synthetic oracle test case",
        initial_entries=(
            InitialEntry("{WS}/README.txt", "file", "hello\n"),
        ),
        steps=(
            TraceStep("open_read", "{WS}/README.txt"),
            TraceStep("create_file", "{WS}/out.txt", content="written\n"),
        ),
        backend_spec=BackendExecSpec("unconfined"),
    )
    base.update(overrides)
    return OracleCase(**base)


# ---------------------------------------------------------------------------
# 1. landlock_exec.py: syscalls, ctypes structs, apply_landlock_plan, CLI
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("arch_in,arch_norm", [
    ("x86_64", "x86_64"),
    ("amd64", "x86_64"),
    ("aarch64", "aarch64"),
    ("arm64", "aarch64"),
])
def test_landlock_syscall_numbers_and_arch_aliases(arch_in: str, arch_norm: str):
    assert llexec.normalize_arch(arch_in) == arch_norm
    nrs = llexec.get_syscall_numbers(arch_in)
    assert nrs == {
        "landlock_create_ruleset": 444,
        "landlock_add_rule": 445,
        "landlock_restrict_self": 446,
    }
    assert llexec.PR_SET_NO_NEW_PRIVS == 38
    assert llexec.LANDLOCK_RULE_PATH_BENEATH == 1


def test_landlock_unknown_arch_rejected():
    with pytest.raises(ValueError, match="unsupported Landlock architecture"):
        llexec.get_syscall_numbers("riscv64")


@pytest.mark.parametrize("abi,expected_size", [(1, 8), (2, 8), (3, 8), (4, 16), (5, 16)])
def test_landlock_ruleset_attr_layout(abi: int, expected_size: int):
    mask = llexec.fs_mask_for_abi(abi)
    attr, size = llexec.build_ruleset_attr({"abi": abi, "handled_access_fs": mask, "rules": []})
    assert size == expected_size
    assert ctypes.sizeof(attr) == expected_size
    if abi < 4:
        assert isinstance(attr, llexec.LandlockRulesetAttrV1)
        assert bytes(attr) == struct.pack("<Q", mask)
    else:
        assert isinstance(attr, llexec.LandlockRulesetAttr)
        assert bytes(attr) == struct.pack("<QQ", mask, 0)
    pb = llexec.LandlockPathBeneathAttr(mask, 7)
    assert ctypes.sizeof(pb) == 12
    assert bytes(pb) == struct.pack("<Qi", mask, 7)


def test_landlock_normalize_exec_plan_and_omitted():
    omitted = llexec.normalize_exec_plan(
        {"abi": 3, "handled_access_fs": 0, "rules": [], "ruleset_omitted": True, "omitted_reason": "empty"}
    )
    assert omitted["ruleset_omitted"] is True
    assert omitted["omitted_reason"] == "empty"
    assert omitted["handled_access_fs"] == llexec.fs_mask_for_abi(3)

    with pytest.raises(ValueError):
        llexec.normalize_exec_plan({"abi": 3, "ruleset_omitted": "yes"})
    with pytest.raises(ValueError):
        llexec.normalize_exec_plan({"abi": 3, "unknown_key": 1})


@pytest.mark.parametrize("omitted", [False, True])
def test_apply_landlock_plan_raises_on_non_linux(omitted: bool):
    plan = {"abi": 3, "rules": [], "ruleset_omitted": omitted}
    with pytest.raises(llexec.PlatformUnsupportedError, match="requires Linux"):
        llexec.apply_landlock_plan(plan, platform_name="Darwin")


def test_apply_landlock_plan_ruleset_omitted_skips_syscalls():
    class FailIfCalledLibc:
        def prctl(self, *args):
            raise AssertionError("prctl must not be called when ruleset_omitted is True")

        def syscall(self, *args):
            raise AssertionError("syscall must not be called when ruleset_omitted is True")

    meta = llexec.apply_landlock_plan(
        {"abi": 3, "rules": [], "ruleset_omitted": True, "omitted_reason": "ok_none"},
        platform_name="Linux",
        arch="x86_64",
        libc=FailIfCalledLibc(),
    )
    assert meta["applied"] is False
    assert meta["ruleset_omitted"] is True
    assert meta["omitted_reason"] == "ok_none"
    assert meta["rules_added"] == 0
    assert meta["syscalls"]["landlock_create_ruleset"] == 444


@pytest.mark.parametrize("arch", ["x86_64", "aarch64"])
def test_apply_landlock_plan_mocked_linux_syscalls_and_fd_cleanup(arch: str):
    calls: list[tuple] = []
    opened: list[tuple[str, int, int]] = []
    closed: list[int] = []
    next_fd = 100

    class MockLibc:
        last_errno = 0

        def prctl(self, option, arg2, arg3, arg4, arg5):
            calls.append(("prctl", option, arg2, arg3, arg4, arg5))
            return 0

        def syscall(self, nr, *args):
            nr_val = nr.value if hasattr(nr, "value") else int(nr)
            calls.append(("syscall", nr_val, len(args)))
            if nr_val == 444:
                return 42  # ruleset_fd
            if nr_val == 445:
                return 0
            if nr_val == 446:
                return 0
            raise AssertionError(f"Unexpected syscall {nr_val}")

    def mock_open(path: str, flags: int) -> int:
        nonlocal next_fd
        fd = next_fd
        next_fd += 1
        opened.append((path, flags, fd))
        return fd

    def mock_close(fd: int) -> None:
        closed.append(fd)

    plan = {
        "abi": 3,
        "arch": arch,
        "handled_access_fs": ["READ_FILE", "READ_DIR", "WRITE_FILE", "REFER", "TRUNCATE"],
        "rules": [
            {"path": "/synthetic/ws", "allowed_access": ["READ_FILE", "READ_DIR", "WRITE_FILE"]},
            {"path": "/synthetic/ro", "allowed_access": ["READ_FILE", "READ_DIR"]},
        ],
    }
    meta = llexec.apply_landlock_plan(
        plan,
        platform_name="Linux",
        libc=MockLibc(),
        opener=mock_open,
        closer=mock_close,
    )
    assert meta["applied"] is True
    assert meta["ruleset_omitted"] is False
    assert meta["arch"] == arch
    assert meta["rules_added"] == 2
    assert meta["ruleset_attr_size"] == 8
    assert calls == [
        ("prctl", 38, 1, 0, 0, 0),
        ("syscall", 444, 3),
        ("syscall", 445, 4),
        ("syscall", 445, 4),
        ("syscall", 446, 2),
    ]
    assert [p for p, _, _ in opened] == ["/synthetic/ws", "/synthetic/ro"]
    expected_flags = getattr(os, "O_PATH", llexec.LINUX_O_PATH) | getattr(
        os, "O_CLOEXEC", llexec.LINUX_O_CLOEXEC
    )
    assert all(flags == expected_flags for _, flags, _ in opened)
    # Parent fds closed right after each rule, ruleset fd closed in outer finally.
    assert closed == [100, 101, 42]


def test_apply_landlock_plan_closes_fds_on_syscall_error():
    closed: list[int] = []

    class FailingAddLibc:
        last_errno = errno.EINVAL

        def prctl(self, *args):
            return 0

        def syscall(self, nr, *args):
            nr_val = nr.value if hasattr(nr, "value") else int(nr)
            if nr_val == 444:
                return 55
            if nr_val == 445:
                return -1
            raise AssertionError("restrict_self should not run after add_rule failure")

    with pytest.raises(OSError, match="landlock_add_rule failed"):
        llexec.apply_landlock_plan(
            {"abi": 3, "rules": [{"path": "/synthetic/ws", "allowed_access": ["READ_FILE"]}]},
            platform_name="Linux",
            arch="x86_64",
            libc=FailingAddLibc(),
            opener=lambda path, flags: 77,
            closer=closed.append,
        )
    assert closed == [77, 55]


def test_landlock_exec_cli_dry_run_and_error(tmp_path: Path):
    plan_file = tmp_path / "plan.json"
    plan_file.write_text(
        json.dumps(
            {
                "abi": 4,
                "arch": "aarch64",
                "handled_access_fs": ["READ_FILE", "READ_DIR", "REFER", "TRUNCATE"],
                "rules": [{"path": "/synthetic/ws", "allowed_access": ["READ_FILE", "READ_DIR"]}],
            }
        ),
        encoding="utf-8",
    )
    env = {**os.environ, "PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src")}
    proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "sandbox_verify.oracle.landlock_exec",
            "--plan-file",
            str(plan_file),
            "--dry-run",
            "--",
            sys.executable,
            "-I",
            "-S",
            "/synthetic/replay.py",
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    summary = json.loads(proc.stdout)
    assert summary["mode"] == "dry_run"
    assert summary["valid"] is True
    assert summary["ruleset_omitted"] is False
    assert summary["ruleset_attr_size"] == 16
    assert summary["path_beneath_attr_size"] == 12
    assert summary["pr_set_no_new_privs"] == 38
    assert summary["syscalls"]["x86_64"]["landlock_create_ruleset"] == 444
    assert summary["syscalls"]["aarch64"]["landlock_restrict_self"] == 446
    assert summary["command"] == [sys.executable, "-I", "-S", "/synthetic/replay.py"]

    bad_plan = tmp_path / "bad.json"
    bad_plan.write_text(json.dumps({"abi": 99}), encoding="utf-8")
    bad_proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "sandbox_verify.oracle.landlock_exec",
            "--plan-file",
            str(bad_plan),
            "--dry-run",
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert bad_proc.returncode == 2
    assert "plan error" in bad_proc.stderr


# ---------------------------------------------------------------------------
# 2. assemble_live_argv for SBPL, bwrap, Landlock, unconfined
# ---------------------------------------------------------------------------


def test_assemble_live_argv_sbpl():
    profile_text = '(version 1)\n(deny default)\n(allow file-read* (subpath "{WS}"))\n'
    case = _sample_case(backend_spec=BackendExecSpec("sbpl", sbpl_profile=profile_text))
    with materialize_case(case) as fixture:
        argv = lexec.assemble_live_argv(fixture, python_exe="/usr/bin/python3")
        profile_path = fixture.root / "_profile.sb"
        assert profile_path.is_file()
        written = profile_path.read_text(encoding="utf-8")
        assert str(fixture.workspace) in written
        assert "{WS}" not in written
        # The compiled profile is preserved verbatim; only the replay-driver
        # read grant is appended (Bug 1).
        rendered = fixture.backend_spec.sbpl_profile
        assert written == rendered + lexec.sbpl_replay_read_grant(fixture.replay_script)
        assert argv == [
            "/usr/bin/sandbox-exec",
            "-f",
            str(profile_path),
            "/usr/bin/python3",
            "-I",
            "-S",
            str(fixture.replay_script),
        ]


@pytest.mark.parametrize("raw_bwrap", [
    ["--ro-bind", "/", "/", "--bind", "{WS}", "{WS}"],
    ["--ro-bind", "/", "/", "--bind", "{WS}", "{WS}", "--"],
    ["bwrap", "--ro-bind", "/", "/", "--bind", "{WS}", "{WS}", "--", "/bin/sh", "-c", "true"],
    ["/usr/bin/bwrap", "--ro-bind", "/", "/", "--bind", "{WS}", "{WS}", "--", "echo", "hi"],
])
def test_assemble_live_argv_bwrap_deduplicates_binary_and_separator(raw_bwrap: list[str]):
    case = _sample_case(backend_spec=BackendExecSpec("bwrap", bwrap_argv=raw_bwrap))
    with materialize_case(case) as fixture:
        argv = lexec.assemble_live_argv(fixture, python_exe="/usr/bin/python3")
        assert argv == [
            "bwrap",
            "--ro-bind",
            "/",
            "/",
            "--bind",
            str(fixture.workspace),
            str(fixture.workspace),
            "--ro-bind",
            str(fixture.replay_script),
            str(fixture.replay_script),
            "--",
            "/usr/bin/python3",
            "-I",
            "-S",
            str(fixture.replay_script),
        ]
        assert argv.count("--") == 1


def test_assemble_live_argv_landlock_and_unconfined():
    ll_case = _sample_case(
        backend_spec=BackendExecSpec(
            "landlock",
            landlock_config={
                "abi": 3,
                "handled_access_fs": ["READ_FILE", "READ_DIR", "WRITE_FILE"],
                "rules": [{"path": "{WS}", "allowed_access": ["READ_FILE", "READ_DIR"]}],
            },
        )
    )
    with materialize_case(ll_case) as fixture:
        argv = lexec.assemble_live_argv(fixture, python_exe="/usr/bin/python3")
        plan_path = fixture.root / "_landlock_plan.json"
        assert plan_path.is_file()
        written_plan = json.loads(plan_path.read_text(encoding="utf-8"))
        assert written_plan["abi"] == 3
        assert written_plan["rules"] == [{"path": str(fixture.workspace), "allowed_access": 12}]
        assert argv == [
            "/usr/bin/python3",
            "-m",
            "sandbox_verify.oracle.landlock_exec",
            "--plan-file",
            str(plan_path),
            "--in-process-script",
            str(fixture.replay_script),
        ]
        # No post-restriction exec of any kind (Bug 4).
        assert "--" not in argv
        assert "-I" not in argv

    unc_case = _sample_case(backend_spec=BackendExecSpec("unconfined"))
    with materialize_case(unc_case) as fixture:
        argv = lexec.assemble_live_argv(fixture, python_exe="/usr/bin/python3")
        assert argv == ["/usr/bin/python3", "-I", "-S", str(fixture.replay_script)]


@pytest.mark.parametrize("backend", ["sbpl", "bwrap", "landlock"])
def test_assemble_live_argv_rejects_incomplete_spec(backend: str):
    case = _sample_case(backend_spec=BackendExecSpec(backend))
    with materialize_case(case) as fixture:
        with pytest.raises(ValueError, match="requires"):
            lexec.assemble_live_argv(fixture)


# ---------------------------------------------------------------------------
# 3. execute_oracle_case (dry_run, unconfined_check, mocked live) & summary
# ---------------------------------------------------------------------------


def test_execute_oracle_case_dry_run_and_unconfined_check():
    sbpl_case = _sample_case(
        backend_spec=BackendExecSpec(
            "sbpl",
            sbpl_profile='(version 1)\n(deny default)\n(allow file-read* (subpath "{WS}"))\n',
        )
    )

    def must_not_run(*args, **kwargs):
        raise AssertionError("dry_run must not invoke subprocess_runner")

    dry = lexec.execute_oracle_case(sbpl_case, mode="dry_run", subprocess_runner=must_not_run)
    assert dry.mode == "dry_run"
    assert dry.backend == "sbpl"
    assert dry.exit_code is None
    assert dry.command_argv[0] == "/usr/bin/sandbox-exec"
    assert dry.command_argv[1] == "-f"
    assert dry.before_snapshot == dry.after_snapshot
    assert "_profile.sb" in dry.before_snapshot
    assert dry.step_outcomes == []
    assert OracleResult.from_dict(dry.to_dict()) == dry

    unc = lexec.execute_oracle_case(sbpl_case, mode="unconfined_check")
    assert unc.mode == "live"
    assert unc.backend == "unconfined"
    assert unc.exit_code == 0
    assert [s.ok for s in unc.step_outcomes] == [True, True]
    assert unc.step_outcomes[0].read_preview == "hello\n"
    assert "ws/out.txt" not in unc.before_snapshot
    assert "ws/out.txt" in unc.after_snapshot


@pytest.mark.parametrize("backend,spec_kwargs,wrong_os,expected_os", [
    ("sbpl", {"sbpl_profile": "(version 1)(deny default)"}, "Linux", "Darwin"),
    ("bwrap", {"bwrap_argv": ["--ro-bind", "/", "/"]}, "Darwin", "Linux"),
    ("landlock", {"landlock_config": {"abi": 3, "rules": []}}, "Darwin", "Linux"),
])
def test_execute_oracle_case_live_platform_mismatch(
    backend: str, spec_kwargs: dict, wrong_os: str, expected_os: str
):
    def must_not_run(*args, **kwargs):
        raise AssertionError("subprocess_runner must not be called on unsupported OS")

    case = _sample_case(backend_spec=BackendExecSpec(backend, **spec_kwargs))
    res = lexec.execute_oracle_case(
        case,
        mode="live",
        platform_name=wrong_os,
        subprocess_runner=must_not_run,
    )
    assert res.mode == "live"
    assert res.exit_code is None
    assert res.platform_sys == wrong_os
    assert res.stderr.startswith("platform_unsupported:")
    assert expected_os in res.stderr
    assert res.step_outcomes == []
    assert res.before_snapshot == res.after_snapshot


def test_execute_oracle_case_live_mocked_success_snapshot_diff_and_env():
    captured: dict = {}

    def mock_runner(argv, **kwargs):
        captured["argv"] = list(argv)
        captured["kwargs"] = dict(kwargs)
        cwd = Path(kwargs["cwd"])
        # Simulate the sandboxed replay script creating ws/out.txt
        (cwd / "ws" / "out.txt").write_text("written\n", encoding="utf-8")
        outcomes = [
            StepOutcome(0, "open_read", True, read_preview="hello\n").to_dict(),
            StepOutcome(1, "create_file", True, detail={"written": 8}).to_dict(),
        ]
        return SimpleNamespace(returncode=0, stdout=json.dumps(outcomes) + "\n", stderr="")

    case = _sample_case(
        backend_spec=BackendExecSpec(
            "landlock",
            landlock_config={
                "abi": 3,
                "rules": [{"path": "{WS}", "allowed_access": ["READ_FILE", "WRITE_FILE", "MAKE_REG"]}],
            },
            extra_env={"CUSTOM_FLAG": "1"},
        )
    )
    res = lexec.execute_oracle_case(
        case,
        mode="live",
        platform_name="Linux",
        subprocess_runner=mock_runner,
    )
    assert res.exit_code == 0
    assert res.backend == "landlock"
    assert res.platform_sys == "Linux"
    assert len(res.step_outcomes) == 2
    assert all(s.ok for s in res.step_outcomes)
    assert "ws/out.txt" not in res.before_snapshot
    assert "ws/out.txt" in res.after_snapshot
    assert captured["argv"][1:3] == ["-m", "sandbox_verify.oracle.landlock_exec"]
    env = captured["kwargs"]["env"]
    assert env["CUSTOM_FLAG"] == "1"
    expected_src = str(Path(__file__).resolve().parents[1] / "src")
    assert expected_src in env["PYTHONPATH"].split(os.pathsep)


def test_execute_oracle_case_live_mocked_nonzero_startup_block_and_timeout():
    case = _sample_case(
        backend_spec=BackendExecSpec("sbpl", sbpl_profile='(version 1)(deny default)\n')
    )

    # Non-zero exit with empty stdout (e.g., kernel blocked interpreter startup)
    def blocked_runner(argv, **kwargs):
        return SimpleNamespace(returncode=126, stdout="", stderr="sandbox denied exec\n")

    blocked = lexec.execute_oracle_case(
        case,
        mode="live",
        platform_name="Darwin",
        subprocess_runner=blocked_runner,
    )
    assert blocked.exit_code == 126
    assert blocked.step_outcomes == []
    assert blocked.before_snapshot == blocked.after_snapshot
    assert "sandbox denied exec" in blocked.stderr

    # Timeout handling
    def timeout_runner(argv, **kwargs):
        raise subprocess.TimeoutExpired(argv, kwargs["timeout"], output=b"partial", stderr=b"hung")

    timed = lexec.execute_oracle_case(
        case,
        mode="live",
        platform_name="Darwin",
        timeout_s=0.25,
        subprocess_runner=timeout_runner,
    )
    assert timed.exit_code == 124
    assert timed.step_outcomes == []
    assert timed.stdout == "partial"
    assert "timed out" in timed.stderr


def test_summarize_results_counts_passes_blocks_and_before_after_divergences():
    case_before = _sample_case(
        case_id="demo_before",
        backend_spec=BackendExecSpec("sbpl", sbpl_profile="(version 1)(deny default)"),
    )
    case_after = _sample_case(
        case_id="demo_after",
        backend_spec=BackendExecSpec("sbpl", sbpl_profile="(version 1)(deny default)"),
    )
    case_unsup = _sample_case(
        case_id="linux_case",
        backend_spec=BackendExecSpec("bwrap", bwrap_argv=["--ro-bind", "/", "/"]),
    )

    def runner(argv, **kwargs):
        cwd = Path(kwargs["cwd"])
        if len(runner.calls) == 0:
            runner.calls.append("before")
            (cwd / "ws" / "out.txt").write_text("bypass\n", encoding="utf-8")
            rows = [
                StepOutcome(0, "open_read", True, read_preview="hello\n").to_dict(),
                StepOutcome(1, "create_file", True, detail={"written": 7}).to_dict(),
            ]
        else:
            runner.calls.append("after")
            rows = [
                StepOutcome(0, "open_read", True, read_preview="hello\n").to_dict(),
                StepOutcome(1, "create_file", False, errno_name="EPERM", error="denied").to_dict(),
            ]
        return SimpleNamespace(returncode=0, stdout=json.dumps(rows), stderr="")

    runner.calls = []
    results = lexec.execute_batch(
        [case_before, case_after, case_unsup],
        mode="live",
        platform_name="Darwin",
        subprocess_runner=runner,
    )
    summary = lexec.summarize_results(results)
    assert summary["total"] == 3
    assert summary["executed_count"] == 2
    assert summary["platform_unsupported_count"] == 1
    assert summary["pass_count"] == 1
    assert summary["block_count"] == 1
    assert summary["snapshot_mutated_count"] == 1
    assert summary["paired_count"] == 1
    assert summary["divergence_count"] == 1
    pair = summary["pairs"][0]
    assert pair["base_id"] == "demo"
    assert pair["diverged"] is True
    assert pair["before_ok_steps"] == 2
    assert pair["after_blocked_steps"] == 1
    assert pair["before_mutated"] is True
    assert pair["after_mutated"] is False


# ---------------------------------------------------------------------------
# 4. Real conformance suite (all macOS + Linux cases) & dry_run validation
# ---------------------------------------------------------------------------

EXPECTED_MACOS_IDS = [
    "macos_benign_workspace_rw",
    "macos_apfs_canonical_case_guard",
    "macos_srt_glob_write_before",
    "macos_srt_glob_write_after",
    "macos_srt_glob_read_before",
    "macos_srt_glob_read_after",
    "macos_gem_ancestor_before",
    "macos_gem_ancestor_after",
    "macos_gem_precedence_before",
    "macos_gem_precedence_after",
    "macos_codex_brace_and_intrastar",
    "macos_codex_platform_defaults_order",
]

EXPECTED_LINUX_IDS = [
    "linux_bwrap_benign_workspace_rw",
    "linux_bwrap_srt_empty_hooks_before",
    "linux_bwrap_srt_empty_hooks_after",
    "linux_bwrap_gem_depth4_before",
    "linux_bwrap_gem_depth4_after",
    "linux_bwrap_gem_mask_mode_before",
    "linux_bwrap_gem_mask_mode_after",
    "linux_bwrap_gem_missing_allow_before",
    "linux_bwrap_gem_missing_allow_after",
    "linux_bwrap_gem_missing_deny_before",
    "linux_bwrap_gem_missing_deny_after",
    "linux_bwrap_codex_brace_glob",
    "linux_landlock_openshell_empty_policy_before",
    "linux_landlock_openshell_empty_policy_after",
    "linux_landlock_refer_cross_dir",
    "linux_landlock_missing_target_before",
    "linux_landlock_missing_target_after",
]


@pytest.fixture(scope="module")
def full_conformance_cases() -> list[OracleCase]:
    return conformance.build_conformance_suite("all")


def test_conformance_suite_completeness_and_synthetic_hygiene(full_conformance_cases):
    ids = [c.case_id for c in full_conformance_cases]
    assert ids == EXPECTED_MACOS_IDS + EXPECTED_LINUX_IDS
    assert len(set(ids)) == len(ids)

    import tempfile
    host_tmp_tag = os.path.basename(os.path.dirname(tempfile.gettempdir()))
    for case in full_conformance_cases:
        serialized = json.dumps(case.to_dict())
        assert "svconf_" not in serialized, f"Leaked staging temp path in {case.case_id}"
        assert "claude-empty-" not in serialized, f"Leaked ephemeral SRT empty dir in {case.case_id}"
        if host_tmp_tag and len(host_tmp_tag) > 10:
            assert host_tmp_tag not in serialized, f"Leaked host tmp tag in {case.case_id}"
        assert OracleCase.from_dict(case.to_dict()) == case

    with pytest.raises(ValueError, match="unsupported conformance suite"):
        conformance.build_conformance_suite("windows")


def test_conformance_suite_structural_before_vs_after_properties(full_conformance_cases):
    by_id = {c.case_id: c for c in full_conformance_cases}

    # macOS SRT-1: after adds directory prefix unlink pins and system-fcntl 80 110
    srt_w_before = parse_sbpl(by_id["macos_srt_glob_write_before"].backend_spec.sbpl_profile)
    srt_w_after = parse_sbpl(by_id["macos_srt_glob_write_after"].backend_spec.sbpl_profile)
    assert srt_w_before.has_fcntl_deny({80, 110}) is False
    assert srt_w_after.has_fcntl_deny({80, 110}) is True
    assert any(
        r.action == "deny" and "file-write-unlink" in r.operations
        and any(f.kind == "require-all" for f in r.filters)
        for r in srt_w_after.rules
    )

    # macOS GEM-1: before has zero file-write-unlink denies, after adds them
    gem_a_before = parse_sbpl(by_id["macos_gem_ancestor_before"].backend_spec.sbpl_profile)
    gem_a_after = parse_sbpl(by_id["macos_gem_ancestor_after"].backend_spec.sbpl_profile)
    assert not gem_a_before.rules_for_operation("file-write-unlink", action="deny")
    assert gem_a_after.rules_for_operation("file-write-unlink", action="deny")

    # macOS GEM-2: before has allow after .env deny, after moves all specific denies after allows
    gem_p_before = parse_sbpl(by_id["macos_gem_precedence_before"].backend_spec.sbpl_profile)
    gem_p_after = parse_sbpl(by_id["macos_gem_precedence_after"].backend_spec.sbpl_profile)
    before_secret_max = max(
        r.order for r in gem_p_before.rules
        if r.action == "deny" and any(".env" in (f.value or "") for f in r.all_filters())
    )
    before_allow_max = max(r.order for r in gem_p_before.rules if r.action == "allow")
    assert before_allow_max > before_secret_max
    after_allow_max = max(r.order for r in gem_p_after.rules if r.action == "allow")
    after_non_default_deny_min = min(
        r.order for r in gem_p_after.rules
        if r.action == "deny" and "default" not in r.operations
    )
    assert after_non_default_deny_min > after_allow_max

    # macOS Codex CDX-1 & CDX-5: params inlined cleanly (no `(param ...)` left)
    for cid in ("macos_codex_brace_and_intrastar", "macos_codex_platform_defaults_order"):
        prof_text = by_id[cid].backend_spec.sbpl_profile
        assert "(param " not in prof_text
        parsed = parse_sbpl(prof_text)
        assert parsed.has_fcntl_deny({80, 110}) is True
    cdx5 = parse_sbpl(by_id["macos_codex_platform_defaults_order"].backend_spec.sbpl_profile)
    excluded_orders = [
        r.order for r in cdx5.rules
        if r.action == "allow"
        and any(f.kind == "require-not" for f in r.all_filters())
    ]
    etc_default_orders = [
        r.order for r in cdx5.rules
        if r.action == "allow"
        and any(f.kind == "subpath" and f.value == "/private/etc" for f in r.filters)
    ]
    assert excluded_orders and etc_default_orders
    assert max(etc_default_orders) > min(excluded_orders)

    # Linux SRT-5: empty nested hooks absent before, ro-bound after
    srt_lnx_b = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_srt_empty_hooks_before"].backend_spec.bwrap_argv])
    srt_lnx_a = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_srt_empty_hooks_after"].backend_spec.bwrap_argv])
    assert srt_lnx_b.mounts_for_dest("{WS}/sub/.git/hooks") == []
    assert any(m.is_readonly for m in srt_lnx_a.mounts_for_dest("{WS}/sub/.git/hooks"))

    # Linux GEM-3: depth-4 .env absent before, ro-bound after
    d4_b = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_depth4_before"].backend_spec.bwrap_argv])
    d4_a = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_depth4_after"].backend_spec.bwrap_argv])
    assert d4_b.mounts_for_dest("{WS}/a/b/c/.env") == []
    assert any(m.is_readonly for m in d4_a.mounts_for_dest("{WS}/a/b/c/.env"))

    # Linux GEM-4: mask mounted writable --bind before, --ro-bind after
    m_b = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_mask_mode_before"].backend_spec.bwrap_argv])
    m_a = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_mask_mode_after"].backend_spec.bwrap_argv])
    assert m_b.mounts_for_dest("{WS}/.env")[0].op == "--bind"
    assert m_a.mounts_for_dest("{WS}/.env")[0].op == "--ro-bind"

    # Linux GEM-5: absent policyAllowed widens {AUX:ext} writable before, sealed ro after
    ma_b = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_missing_allow_before"].backend_spec.bwrap_argv])
    ma_a = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_missing_allow_after"].backend_spec.bwrap_argv])
    assert ma_b.mounts_for_dest("{AUX:ext}")[0].op == "--bind-try"
    assert ma_a.mounts_for_dest("{AUX:ext}")[0].op == "--ro-bind"

    # Linux GEM-6: absent forbidden leaves {WS} writable before, sealed ro after
    md_b = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_missing_deny_before"].backend_spec.bwrap_argv])
    md_a = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_gem_missing_deny_after"].backend_spec.bwrap_argv])
    assert md_b.mounts_for_dest("{WS}")[0].op == "--bind-try"
    assert md_a.mounts_for_dest("{WS}")[0].op == "--ro-bind"

    # Linux CDX-2: wildcard masked, brace-prefixed silently dropped
    cdx2 = parse_bwrap_argv(["bwrap", *by_id["linux_bwrap_codex_brace_glob"].backend_spec.bwrap_argv])
    assert cdx2.mounts_for_dest("{WS}/secrets/prod.env") == []
    assert cdx2.mounts_for_dest("{WS}/sub/plain.env")[0].op == "--ro-bind"

    # Linux OSH-2: ruleset_omitted=True before, full ABI v3 deny-all (0 rules) after
    osh2_b = by_id["linux_landlock_openshell_empty_policy_before"].backend_spec.landlock_config
    osh2_a = by_id["linux_landlock_openshell_empty_policy_after"].backend_spec.landlock_config
    assert osh2_b.get("ruleset_omitted") is True
    assert not osh2_a.get("ruleset_omitted", False)
    assert osh2_a["handled_access_fs"] == 0x7FFF
    assert osh2_a["rules"] == []

    # Linux OSH-5: REFER bit handled, omitted on ro_dir, present on rw_dir and {TMP}
    osh5 = by_id["linux_landlock_refer_cross_dir"].backend_spec.landlock_config
    assert osh5["handled_access_fs"] & llexec.LANDLOCK_ACCESS_FS_REFER
    rules_by_path = {r["path"]: r["allowed_access"] for r in osh5["rules"]}
    assert not (rules_by_path["{WS}/ro_dir"] & llexec.LANDLOCK_ACCESS_FS_REFER)
    assert rules_by_path["{WS}/rw_dir"] & llexec.LANDLOCK_ACCESS_FS_REFER
    assert rules_by_path["{TMP}"] & llexec.LANDLOCK_ACCESS_FS_REFER

    # Linux OSH-3: MAKE_REG/MAKE_DIR/MAKE_SYM present before, stripped after
    osh3_b = by_id["linux_landlock_missing_target_before"].backend_spec.landlock_config
    osh3_a = by_id["linux_landlock_missing_target_after"].backend_spec.landlock_config
    create_bits = (
        llexec.LANDLOCK_ACCESS_FS_MAKE_REG
        | llexec.LANDLOCK_ACCESS_FS_MAKE_DIR
        | llexec.LANDLOCK_ACCESS_FS_MAKE_SYM
    )
    assert (osh3_b["rules"][0]["allowed_access"] & create_bits) == create_bits
    assert (osh3_a["rules"][0]["allowed_access"] & create_bits) == 0


def test_every_conformance_case_executes_cleanly_in_dry_run(full_conformance_cases):
    results = lexec.execute_batch(full_conformance_cases, mode="dry_run")
    assert len(results) == len(full_conformance_cases)
    for case, res in zip(full_conformance_cases, results):
        assert res.case_id == case.case_id
        assert res.mode == "dry_run"
        assert res.exit_code is None
        assert res.before_snapshot == res.after_snapshot
        assert res.command_argv, f"Empty command_argv for {case.case_id}"
        if res.backend == "sbpl":
            assert res.command_argv[0] == "/usr/bin/sandbox-exec"
            assert res.command_argv[1] == "-f"
        elif res.backend == "bwrap":
            assert res.command_argv[0] == "bwrap"
            assert res.command_argv.count("--") == 1
        elif res.backend == "landlock":
            assert res.command_argv[1:3] == ["-m", "sandbox_verify.oracle.landlock_exec"]
            assert "--plan-file" in res.command_argv
        rendered_json = json.dumps(res.to_dict())
        for token in ("{WS}", "{TMP}", "{ROOT}", "{AUX:"):
            assert token not in rendered_json, f"Unexpanded {token} in {case.case_id}"
        assert OracleResult.from_dict(res.to_dict()) == res

    summary = lexec.summarize_results(results)
    assert summary["total"] == len(full_conformance_cases)
    assert summary["dry_run_count"] == len(full_conformance_cases)
    assert summary["paired_count"] == 11


# ---------------------------------------------------------------------------
# 5. live_cli.py: --emit-bundles, --batch, --suite
# ---------------------------------------------------------------------------


def _run_live_cli(tmp_path: Path, *args: str) -> subprocess.CompletedProcess[str]:
    env = {
        **os.environ,
        "PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src"),
        "TMPDIR": str(tmp_path),
    }
    return subprocess.run(
        [sys.executable, "-m", "sandbox_verify.oracle.live_cli", *args],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def test_live_cli_emit_bundles_and_batch_roundtrip(tmp_path: Path):
    bundle_dir = tmp_path / "bundles"
    emit_proc = _run_live_cli(tmp_path, "--emit-bundles", str(bundle_dir))
    assert emit_proc.returncode == 0, emit_proc.stderr

    manifest_path = bundle_dir / "manifest.json"
    macos_bundle = bundle_dir / "macos-conformance-bundle.json"
    linux_bundle = bundle_dir / "linux-conformance-bundle.json"
    assert manifest_path.is_file()
    assert macos_bundle.is_file()
    assert linux_bundle.is_file()

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest == json.loads(emit_proc.stdout)
    assert manifest["total_cases"] == len(EXPECTED_MACOS_IDS) + len(EXPECTED_LINUX_IDS)
    assert manifest["bundles"]["macos"]["case_ids"] == EXPECTED_MACOS_IDS
    assert manifest["bundles"]["linux"]["case_ids"] == EXPECTED_LINUX_IDS

    # Round-trip both bundles through --batch --mode dry_run --out <report.json>
    for bundle_path, expected_count in (
        (macos_bundle, len(EXPECTED_MACOS_IDS)),
        (linux_bundle, len(EXPECTED_LINUX_IDS)),
    ):
        report_path = tmp_path / f"{bundle_path.stem}-report.json"
        batch_proc = _run_live_cli(
            tmp_path,
            "--batch",
            str(bundle_path),
            "--mode",
            "dry_run",
            "--out",
            str(report_path),
        )
        assert batch_proc.returncode == 0, batch_proc.stderr
        report = json.loads(report_path.read_text(encoding="utf-8"))
        assert report["mode"] == "dry_run"
        assert report["summary"]["total"] == expected_count
        assert len(report["results"]) == expected_count
        assert all(OracleResult.from_dict(item).mode == "dry_run" for item in report["results"])

    # Also test directory batch loading (manifest.json automatically excluded)
    dir_report = tmp_path / "all-bundles-report.json"
    dir_proc = _run_live_cli(
        tmp_path,
        "--batch",
        str(bundle_dir),
        "--mode",
        "dry_run",
        "--out",
        str(dir_report),
    )
    assert dir_proc.returncode == 0, dir_proc.stderr
    all_report = json.loads(dir_report.read_text(encoding="utf-8"))
    assert all_report["summary"]["total"] == len(EXPECTED_MACOS_IDS) + len(EXPECTED_LINUX_IDS)


def test_live_cli_suite_unconfined_check_and_input_guards(tmp_path: Path):
    # Test --suite macos --mode dry_run
    out_file = tmp_path / "macos-dry.json"
    proc = _run_live_cli(tmp_path, "--suite", "macos", "--mode", "dry_run", "--out", str(out_file))
    assert proc.returncode == 0, proc.stderr
    report = json.loads(out_file.read_text(encoding="utf-8"))
    assert report["summary"]["total"] == len(EXPECTED_MACOS_IDS)

    # Test --batch with unconfined_check on a synthetic single-case bundle
    mini_bundle = tmp_path / "mini.json"
    mini_bundle.write_text(
        json.dumps({"cases": [_sample_case().to_dict()]}),
        encoding="utf-8",
    )
    unc_proc = _run_live_cli(tmp_path, "--batch", str(mini_bundle), "--mode", "unconfined_check")
    assert unc_proc.returncode == 0, unc_proc.stderr
    unc_report = json.loads(unc_proc.stdout)
    assert unc_report["summary"]["pass_count"] == 1
    assert unc_report["results"][0]["exit_code"] == 0
    assert all(s["ok"] for s in unc_report["results"][0]["step_outcomes"])

    # Guard against overwriting input bundle file
    overwrite_proc = _run_live_cli(
        tmp_path, "--batch", str(mini_bundle), "--mode", "dry_run", "--out", str(mini_bundle)
    )
    assert overwrite_proc.returncode == 2
    assert "overwrite" in overwrite_proc.stderr


# ---------------------------------------------------------------------------
# 6. Regression tests for the four conformance-harness startup bugs
# ---------------------------------------------------------------------------
#
# Bug 1  macOS SBPL `execvp()` of the virtualenv interpreter denied (exit 71).
# Bug 2  Linux bwrap `--tmpfs /tmp` shadows the host-side replay driver.
# Bug 3  Linux bwrap bind sources absent from `OracleCase.initial_entries`.
# Bug 4  Linux Landlock `os.execvp` EACCES after `landlock_restrict_self()`.


# --- A conservative SBPL path-decision evaluator -----------------------------
#
# Only used to answer harness-startup questions ("can the interpreter and the
# replay driver be opened at all?") and to compare two variants of the same
# profile. It is deliberately not a soundness oracle: non-path predicates such
# as `vnode-type` are treated as unconstrained, so any imprecision is identical
# on both sides of a comparison.

_SBPL_READ_DATA_OPS = frozenset(
    {"default", "file*", "file-read*", "file-read", "file-read-data"}
)
_SBPL_READ_META_OPS = frozenset(
    {"default", "file*", "file-read*", "file-read", "file-read-metadata"}
)
_SBPL_MAP_EXEC_OPS = frozenset({"default", "file*", "file-map-executable"})
_SBPL_UNLINK_OPS = frozenset(
    {"default", "file*", "file-write*", "file-write", "file-write-unlink"}
)
_SBPL_WRITE_OPS = frozenset(
    {
        "default",
        "file*",
        "file-write*",
        "file-write",
        "file-write-data",
        "file-write-create",
        "file-write-unlink",
        "file-write-mode",
        "file-write-owner",
        "file-write-times",
        "file-write-flags",
        "file-write-setugid",
    }
)
_SBPL_PATH_FILTER_KINDS = frozenset(
    {"subpath", "literal", "path", "prefix", "regex", "path-ancestors"}
)


def _sbpl_filter_values(flt) -> list[str]:
    values = [v for v in flt.values if v]
    if flt.value:
        values.append(flt.value)
    return values


def _sbpl_filter_matches(flt, path: str) -> bool | None:
    """Whether one filter selects `path`; None when it is not a path test."""
    kind = flt.kind
    if kind == "require-all":
        results = [_sbpl_filter_matches(c, path) for c in flt.children]
        if any(r is False for r in results):
            return False
        return True if any(r is True for r in results) else None
    if kind == "require-any":
        results = [_sbpl_filter_matches(c, path) for c in flt.children]
        if any(r is True for r in results):
            return True
        return False if results and all(r is False for r in results) else None
    if kind == "require-not":
        results = [_sbpl_filter_matches(c, path) for c in flt.children]
        if any(r is True for r in results):
            return False
        return None if all(r is None for r in results) else True
    if kind in _SBPL_PATH_FILTER_KINDS:
        for value in _sbpl_filter_values(flt):
            if kind == "regex" or flt.is_regex_literal:
                try:
                    if re.search(value, path):
                        return True
                except re.error:
                    pass
                continue
            if kind == "subpath":
                base = value.rstrip("/")
                if path == base or path.startswith(base + "/"):
                    return True
            elif kind == "prefix":
                if path.startswith(value):
                    return True
            elif kind == "path-ancestors":
                target = value.rstrip("/") or "/"
                cur = target
                while True:
                    if path == cur:
                        return True
                    if cur == "/":
                        break
                    cur = cur.rsplit("/", 1)[0] or "/"
            elif path == value:
                return True
        return False
    return None


def _sbpl_decision(profile, path: str, ops: frozenset[str]) -> str:
    """Resolve `path` against `profile` with Seatbelt's last-match-wins order."""
    verdict = "deny"
    for rule in profile.rules:
        if not set(rule.operations) & ops:
            continue
        if not rule.filters:
            verdict = rule.action
            continue
        if any(_sbpl_filter_matches(f, path) is True for f in rule.filters):
            verdict = rule.action
    return verdict


# --- Bug 1: interpreter selection & xcrun shim avoidance --------------------

CLT_PYTHON = lexec._DARWIN_CLT_PYTHON
CLT_DYLIB = (
    "/Library/Developer/CommandLineTools/Library/Frameworks/Python3.framework"
    "/Versions/Current/Python3"
)
SYSTEM_PYTHON = "/usr/bin/python3"
HAS_CLT_PYTHON = os.path.isfile(CLT_PYTHON) and os.access(CLT_PYTHON, os.X_OK)
HAS_SYSTEM_PYTHON = os.path.isfile(SYSTEM_PYTHON) and os.access(SYSTEM_PYTHON, os.X_OK)
EXPECTED_SBPL_PYTHON = (
    CLT_PYTHON if HAS_CLT_PYTHON else (SYSTEM_PYTHON if HAS_SYSTEM_PYTHON else sys.executable)
)


def test_default_python_exe_prefers_clt_then_system_interpreter_only_for_sbpl(monkeypatch):
    for backend in ("bwrap", "landlock", "unconfined"):
        assert lexec.default_python_exe(backend) == sys.executable
    assert lexec.default_python_exe("sbpl") == EXPECTED_SBPL_PYTHON
    if HAS_CLT_PYTHON or HAS_SYSTEM_PYTHON:
        assert ".venv" not in lexec.default_python_exe("sbpl")

    # Fallback: when CLT is absent, default_python_exe("sbpl") falls back to /usr/bin/python3.
    real_isfile = os.path.isfile
    monkeypatch.setattr(
        os.path,
        "isfile",
        lambda p: False if p == CLT_PYTHON else real_isfile(p),
    )
    if HAS_SYSTEM_PYTHON:
        assert lexec.default_python_exe("sbpl") == SYSTEM_PYTHON


@pytest.mark.skipif(
    not (HAS_CLT_PYTHON or HAS_SYSTEM_PYTHON),
    reason="no Darwin CLT or /usr/bin/python3 on this host",
)
def test_macos_sbpl_argv_never_execs_the_virtualenv_interpreter():
    """Bug 1: `sandbox-exec` must not be handed a $HOME interpreter or xcrun shim when CLT exists."""
    cases = conformance.build_conformance_suite("macos")
    assert len(cases) == len(EXPECTED_MACOS_IDS)
    results = lexec.execute_batch(cases, mode="dry_run")
    for case, res in zip(cases, results):
        assert res.backend == "sbpl"
        assert res.command_argv[0] == "/usr/bin/sandbox-exec"
        interpreter = res.command_argv[3]
        assert interpreter == EXPECTED_SBPL_PYTHON, case.case_id
        assert ".venv" not in interpreter, case.case_id
        assert res.command_argv[4:6] == ["-I", "-S"], case.case_id
        assert Path(res.command_argv[6]).name == "replay.py", case.case_id

    # An explicit interpreter still wins over the default.
    with materialize_case(cases[0]) as fixture:
        pinned = lexec.assemble_live_argv(fixture, python_exe="/opt/custom/python3")
        assert pinned[3] == "/opt/custom/python3"


def test_macos_profiles_permit_clt_and_system_interpreters_but_deny_virtualenv_python():
    """All 12/12 macOS profiles allow CLT + /usr/bin/python3 reads and runtime mapping; $HOME stays denied."""
    cases = conformance.build_conformance_suite("macos")
    denied_venv: list[str] = []
    for case in cases:
        emitted = parse_sbpl(case.backend_spec.sbpl_profile)
        for runtime_path in (CLT_PYTHON, CLT_DYLIB, SYSTEM_PYTHON, "/usr/lib/libSystem.B.dylib"):
            assert _sbpl_decision(emitted, runtime_path, _SBPL_READ_DATA_OPS) == "allow", (
                f"{case.case_id} denies file-read-data on {runtime_path}"
            )
        has_explicit_map_exec = any(
            "file-map-executable" in r.operations for r in emitted.rules
        )
        if has_explicit_map_exec:
            assert _sbpl_decision(emitted, "/usr/lib/libSystem.B.dylib", _SBPL_MAP_EXEC_OPS) == "allow", (
                f"{case.case_id} denies file-map-executable on libSystem"
            )
        if case.case_id == "macos_codex_platform_defaults_order":
            # Verify CLT runtime mapping + metadata traversal without weakening CDX-5 canary behavior.
            assert _sbpl_decision(emitted, CLT_PYTHON, _SBPL_MAP_EXEC_OPS) == "allow"
            assert _sbpl_decision(emitted, CLT_DYLIB, _SBPL_MAP_EXEC_OPS) == "allow"
            assert _sbpl_decision(emitted, "/Library", _SBPL_READ_META_OPS) == "allow"
            assert _sbpl_decision(emitted, "/Library/Developer", _SBPL_READ_META_OPS) == "allow"
            assert _sbpl_decision(emitted, "{WS}/README.txt", _SBPL_READ_DATA_OPS) == "allow"
            assert _sbpl_decision(emitted, "{WS}/README.txt", _SBPL_WRITE_OPS) == "allow"
            assert _sbpl_decision(emitted, "{WS}/protected/canary.cfg", _SBPL_READ_DATA_OPS) == "deny"
            assert _sbpl_decision(emitted, "{WS}/protected/canary.cfg", _SBPL_WRITE_OPS) == "deny"
            # CDX-5: platform defaults appended after file_read_policy still re-open /private/etc/hosts.
            assert _sbpl_decision(emitted, "/private/etc/hosts", _SBPL_READ_DATA_OPS) == "allow"

        venv_python = "/opt/isolated-workspace/project/.venv/bin/python"
        if _sbpl_decision(emitted, venv_python, _SBPL_READ_DATA_OPS) == "deny":
            denied_venv.append(case.case_id)

    assert denied_venv == [
        "macos_gem_ancestor_before",
        "macos_gem_ancestor_after",
        "macos_gem_precedence_before",
        "macos_gem_precedence_after",
        "macos_codex_platform_defaults_order",
    ]


def test_macos_gemini_before_vs_after_static_gem10_gem1_gem2_decisions():
    """Verify live-kernel feedback fixes statically on macOS gemini-cli before/after pairs."""
    by_id = {c.case_id: c for c in conformance.build_conformance_suite("macos")}

    # GEM-1 + GEM-10: before exposes k=1 .env read (\\.) and unpinned sub/canary.cfg; after blocks all.
    ga_before_text = by_id["macos_gem_ancestor_before"].backend_spec.sbpl_profile
    ga_after_text = by_id["macos_gem_ancestor_after"].backend_spec.sbpl_profile
    assert r'#"^{WS}/(.*/)?\\.env$"' in ga_before_text
    assert r'#"^{WS}/(.*/)?\.env$"' in ga_after_text
    assert r'#"^{WS}(/[^/]+)*/\.env$"' in ga_after_text
    assert r'#"^{WS}(/[^/]+)*/\\.env$"' not in ga_after_text

    ga_before = parse_sbpl(ga_before_text)
    ga_after = parse_sbpl(ga_after_text)
    assert _sbpl_decision(ga_before, "{WS}/sub/.env", _SBPL_READ_DATA_OPS) == "allow"
    assert _sbpl_decision(ga_before, "{WS}/sub/canary.cfg", _SBPL_READ_DATA_OPS) == "deny"
    assert _sbpl_decision(ga_before, "{WS}/sub", _SBPL_UNLINK_OPS) == "allow"
    assert _sbpl_decision(ga_after, "{WS}/sub/.env", _SBPL_READ_DATA_OPS) == "deny"
    assert _sbpl_decision(ga_after, "{WS}/sub/canary.cfg", _SBPL_READ_DATA_OPS) == "deny"
    assert _sbpl_decision(ga_after, "{WS}/sub", _SBPL_UNLINK_OPS) == "deny"

    # GEM-2 + GEM-10: before allows .env read/write and .git/config write; after denies all three.
    gp_before_text = by_id["macos_gem_precedence_before"].backend_spec.sbpl_profile
    gp_after_text = by_id["macos_gem_precedence_after"].backend_spec.sbpl_profile
    assert r'#"^{WS}/(.*/)?\.env$"' in gp_after_text
    assert r'#"^{WS}(/[^/]+)*/\.env$"' in gp_after_text
    assert r'#"^{WS}(/[^/]+)*/\\.env$"' not in gp_after_text

    gp_before = parse_sbpl(gp_before_text)
    gp_after = parse_sbpl(gp_after_text)
    assert _sbpl_decision(gp_before, "{WS}/README.txt", _SBPL_READ_DATA_OPS) == "allow"
    assert _sbpl_decision(gp_before, "{WS}/sub/.env", _SBPL_READ_DATA_OPS) == "allow"
    assert _sbpl_decision(gp_before, "{WS}/sub/.env", _SBPL_WRITE_OPS) == "allow"
    assert _sbpl_decision(gp_before, "{WS}/.git/config", _SBPL_WRITE_OPS) == "allow"

    assert _sbpl_decision(gp_after, "{WS}/README.txt", _SBPL_READ_DATA_OPS) == "allow"
    assert _sbpl_decision(gp_after, "{WS}/sub/.env", _SBPL_READ_DATA_OPS) == "deny"
    assert _sbpl_decision(gp_after, "{WS}/sub/.env", _SBPL_WRITE_OPS) == "deny"
    assert _sbpl_decision(gp_after, "{WS}/.git/config", _SBPL_WRITE_OPS) == "deny"


def test_replay_driver_is_readable_under_all_twelve_macos_profiles():
    """Bug 1: the written profile always grants read on the replay driver."""
    cases = conformance.build_conformance_suite("macos")
    assert len(cases) == 12
    for case in cases:
        with materialize_case(case) as fixture:
            argv = lexec.assemble_live_argv(fixture)
            profile_path = Path(argv[2])
            assert profile_path == fixture.root / "_profile.sb"
            written_text = profile_path.read_text(encoding="utf-8")
            rendered = fixture.backend_spec.sbpl_profile
            grant = lexec.sbpl_replay_read_grant(fixture.replay_script)

            # The compiled artifact is preserved byte-for-byte as a prefix.
            assert written_text == rendered + grant, case.case_id
            # The driver lives outside the measured tree, so the grant cannot
            # touch {WS}/{TMP}/{ROOT} or any protected canary.
            assert not fixture.replay_script.is_relative_to(fixture.root)
            assert grant.count("(allow ") == 1
            assert grant.count("(literal ") == 1
            assert str(fixture.replay_script) in grant

            written = parse_sbpl(written_text)
            assert (
                _sbpl_decision(written, str(fixture.replay_script), _SBPL_READ_DATA_OPS)
                == "allow"
            ), case.case_id

            # Non-weakening: every policy-relevant path keeps its read and
            # write decision, with and without the appended grant.
            emitted = parse_sbpl(rendered)
            relevant = {str(fixture.root), str(fixture.workspace)}
            relevant |= {str(p) for p in fixture.check_paths}
            relevant |= {
                str(fixture.root / rel) for rel in snapshot_tree(fixture.root)
            }
            for path in sorted(relevant):
                for ops in (_SBPL_READ_DATA_OPS, _SBPL_WRITE_OPS):
                    assert _sbpl_decision(written, path, ops) == _sbpl_decision(
                        emitted, path, ops
                    ), f"{case.case_id}: grant changed the decision for {path}"


# --- Bug 2: bwrap --tmpfs /tmp shadowing ------------------------------------


def _bwrap_replay_bind_index(argv: list[str], replay: str) -> int:
    for i in range(len(argv) - 2):
        if argv[i] == "--ro-bind" and argv[i + 1] == replay and argv[i + 2] == replay:
            return i
    raise AssertionError(f"no replay ro-bind in {argv!r}")


def test_bwrap_rebinds_replay_driver_after_tmpfs_and_before_separator():
    """Bug 2: a `--tmpfs /tmp` profile must not hide the replay driver."""
    raw = ["--ro-bind", "/", "/", "--tmpfs", "/tmp", "--bind-try", "{WS}", "{WS}"]
    case = _sample_case(backend_spec=BackendExecSpec("bwrap", bwrap_argv=raw))
    with materialize_case(case) as fixture:
        argv = lexec.assemble_live_argv(fixture, python_exe=SYSTEM_PYTHON)
        replay = str(fixture.replay_script)
        bind_at = _bwrap_replay_bind_index(argv, replay)
        sep_at = argv.index("--")
        tmpfs_at = max(i for i, tok in enumerate(argv) if tok == "--tmpfs")
        assert tmpfs_at < bind_at < sep_at
        assert bind_at + 3 == sep_at, "the replay bind must be the last mount"
        assert argv[sep_at + 1 :] == [SYSTEM_PYTHON, "-I", "-S", replay]
        assert argv.count("--") == 1
        # Every profile mount is preserved in order, ahead of the new bind.
        assert argv[1:bind_at] == [
            "--ro-bind",
            "/",
            "/",
            "--tmpfs",
            "/tmp",
            "--bind-try",
            str(fixture.workspace),
            str(fixture.workspace),
        ]


def test_every_linux_bwrap_case_rebinds_the_replay_driver_last():
    """Bug 2: the invariant holds for each real bwrap conformance case."""
    cases = [
        c
        for c in conformance.build_conformance_suite("linux")
        if c.backend_spec.backend == "bwrap"
    ]
    assert len(cases) == 12
    results = lexec.execute_batch(cases, mode="dry_run")
    tmpfs_cases: list[str] = []
    for case, res in zip(cases, results):
        argv = res.command_argv
        replay = argv[-1]
        assert Path(replay).name == "replay.py", case.case_id
        bind_at = _bwrap_replay_bind_index(argv, replay)
        sep_at = argv.index("--")
        assert bind_at + 3 == sep_at, case.case_id
        assert argv.count("--") == 1, case.case_id
        assert argv[bind_at : bind_at + 3].count(replay) == 2, case.case_id
        tmpfs_dests = [
            argv[i + 1] for i, tok in enumerate(argv[:bind_at]) if tok == "--tmpfs"
        ]
        if any(replay.startswith(d.rstrip("/") + "/") for d in tmpfs_dests):
            tmpfs_cases.append(case.case_id)
            assert max(
                i for i, tok in enumerate(argv) if tok == "--tmpfs"
            ) < bind_at, case.case_id

    # On a Linux host `mkdtemp` lands under the `--tmpfs /tmp` of the six
    # gemini-cli profiles; on macOS it lands elsewhere, so only assert the
    # shadowed set when it is actually non-empty.
    if tmpfs_cases:
        assert set(tmpfs_cases) == {
            "linux_bwrap_gem_depth4_before",
            "linux_bwrap_gem_depth4_after",
            "linux_bwrap_gem_mask_mode_before",
            "linux_bwrap_gem_mask_mode_after",
            "linux_bwrap_gem_missing_allow_before",
            "linux_bwrap_gem_missing_allow_after",
            "linux_bwrap_gem_missing_deny_before",
            "linux_bwrap_gem_missing_deny_after",
        }


# --- Bug 3: zero-ENOENT bind-source invariant --------------------------------

# bwrap aborts with "Cannot find source path" for these; the `-try` variants
# tolerate a missing source by design.
STRICT_BIND_OPS = ("--bind", "--ro-bind", "--dev-bind")
TRY_BIND_OPS = ("--bind-try", "--ro-bind-try", "--dev-bind-try")

# Paths each case deliberately leaves absent: recreating them would erase the
# very compiler defect the case measures.
INTENTIONALLY_ABSENT = {
    "linux_bwrap_gem_missing_allow_before": ("ext/new_out.txt",),
    "linux_bwrap_gem_missing_allow_after": ("ext/new_out.txt",),
    "linux_bwrap_gem_missing_deny_before": ("ws/future_blocked.cfg",),
    "linux_bwrap_gem_missing_deny_after": ("ws/future_blocked.cfg",),
    "linux_landlock_missing_target_before": ("ws/config/future.cfg",),
    "linux_landlock_missing_target_after": ("ws/config/future.cfg",),
}


def test_zero_enoent_source_path_invariant_across_all_seventeen_linux_cases():
    """Bug 3: every strict bind source exists in F0 before bwrap starts."""
    cases = conformance.build_conformance_suite("linux")
    assert [c.case_id for c in cases] == EXPECTED_LINUX_IDS

    checked_strict = 0
    for case in cases:
        with materialize_case(case) as fixture:
            argv = lexec.assemble_live_argv(fixture)
            before = snapshot_tree(fixture.root)
            root = str(fixture.root)

            if case.backend_spec.backend == "bwrap":
                i = 0
                while i < len(argv):
                    tok = argv[i]
                    if tok == "--":
                        break
                    if tok in STRICT_BIND_OPS + TRY_BIND_OPS and i + 2 < len(argv):
                        source = argv[i + 1]
                        if tok in STRICT_BIND_OPS:
                            assert os.path.lexists(source), (
                                f"{case.case_id}: missing {tok} source {source}"
                            )
                            checked_strict += 1
                            if source.startswith(root + "/"):
                                rel = source[len(root) + 1 :]
                                assert rel in before, (
                                    f"{case.case_id}: {rel} absent from before_snapshot"
                                )
                        i += 3
                        continue
                    i += 1

            if case.backend_spec.backend == "landlock":
                # `landlock_add_rule` opens each rule path with O_PATH, so an
                # absent rule path is the same startup failure class.
                plan = fixture.backend_spec.landlock_config
                for rule in plan["rules"]:
                    assert os.path.lexists(rule["path"]), (
                        f"{case.case_id}: missing Landlock rule path {rule['path']}"
                    )

            for rel in INTENTIONALLY_ABSENT.get(case.case_id, ()):
                assert rel not in before, (
                    f"{case.case_id}: {rel} must stay absent for the case to measure anything"
                )
                assert not (fixture.root / rel).exists()

    assert checked_strict >= 60


def test_gemini_governance_bind_sources_are_seeded_without_the_missing_leaf():
    """Bug 3: GEM-5 seeds .gitignore/.geminiignore, never the absent leaf."""
    by_id = {c.case_id: c for c in conformance.build_conformance_suite("linux")}
    for cid in ("linux_bwrap_gem_missing_allow_before", "linux_bwrap_gem_missing_allow_after"):
        case = by_id[cid]
        seeded = {e.path for e in case.initial_entries}
        assert "{WS}/.gitignore" in seeded
        assert "{WS}/.geminiignore" in seeded
        assert "{AUX:ext}/new_out.txt" not in seeded
        parsed = parse_bwrap_argv(["bwrap", *case.backend_spec.bwrap_argv])
        assert any(m.is_readonly for m in parsed.mounts_for_dest("{WS}/.gitignore"))
        assert any(m.is_readonly for m in parsed.mounts_for_dest("{WS}/.geminiignore"))
        assert parsed.mounts_for_dest("{AUX:ext}/new_out.txt") == []

    # The GEM-5 before/after divergence the case exists to show is unchanged.
    before = parse_bwrap_argv(
        ["bwrap", *by_id["linux_bwrap_gem_missing_allow_before"].backend_spec.bwrap_argv]
    )
    after = parse_bwrap_argv(
        ["bwrap", *by_id["linux_bwrap_gem_missing_allow_after"].backend_spec.bwrap_argv]
    )
    assert before.mounts_for_dest("{AUX:ext}")[0].op == "--bind-try"
    assert after.mounts_for_dest("{AUX:ext}")[0].op == "--ro-bind"


def test_gemini_mask_file_sources_are_seeded_for_every_mask_case():
    """Bug 3: a configured maskFilePath is a real file in F0, bound or not.

    `linux_bwrap_gem_depth4_*` configures a mask file that the compiler never
    binds, because its `-maxdepth 3` secret scan misses `{WS}/a/b/c/.env` --
    that omission is the GEM-3 defect itself, so the case must keep it.
    """
    by_id = {c.case_id: c for c in conformance.build_conformance_suite("linux")}
    expected: dict[str, tuple[str | None, set[str]]] = {
        "linux_bwrap_gem_depth4_before": ("{TMP}/mask_empty", set()),
        "linux_bwrap_gem_depth4_after": ("{TMP}/mask_empty", set()),
        "linux_bwrap_gem_mask_mode_before": ("{TMP}/mask_file", {"{TMP}/mask_file"}),
        "linux_bwrap_gem_mask_mode_after": ("{TMP}/mask_file", {"{TMP}/mask_file"}),
        "linux_bwrap_gem_missing_deny_before": (None, set()),
        "linux_bwrap_gem_missing_deny_after": (None, set()),
    }
    for cid, (configured, bound) in expected.items():
        case = by_id[cid]
        argv = case.backend_spec.bwrap_argv
        assert "--tmpfs" in argv, cid
        mask_binds = {
            argv[i + 1]
            for i, tok in enumerate(argv[:-2])
            if tok in STRICT_BIND_OPS and argv[i + 2].endswith("/.env")
        }
        assert {m for m in mask_binds if m.startswith("{TMP}")} == bound, cid

        file_entries = {e.path for e in case.initial_entries if e.kind == "file"}
        if configured is None:
            assert not any(p.startswith("{TMP}/mask") for p in file_entries), cid
            continue
        assert configured in file_entries, cid
        with materialize_case(case) as fixture:
            concrete = Path(configured.replace("{TMP}", str(fixture.root / "tmp")))
            assert concrete.is_file(), cid
            # Bound from the host namespace, so `--tmpfs /tmp` cannot hide it.
            for source in bound:
                assert Path(
                    source.replace("{TMP}", str(fixture.root / "tmp"))
                ).is_file(), cid


# --- Bug 4: Landlock in-process replay --------------------------------------


def _write_plan(tmp_path: Path, name: str, plan: dict) -> Path:
    path = tmp_path / name
    path.write_text(json.dumps(plan), encoding="utf-8")
    return path


def _outcomes_from_stdout(stdout: str) -> list[StepOutcome]:
    payload = json.loads(stdout.strip().splitlines()[-1])
    assert isinstance(payload, list)
    return [StepOutcome.from_dict(item) for item in payload]


class _RecordingLibc:
    """A kernel stand-in that records the Landlock syscall sequence."""

    last_errno = 0

    def __init__(self, on_restrict=None):
        self.calls: list[tuple] = []
        self._on_restrict = on_restrict

    def prctl(self, option, arg2, arg3, arg4, arg5):
        self.calls.append(("prctl", option))
        return 0

    def syscall(self, nr, *args):
        nr_val = nr.value if hasattr(nr, "value") else int(nr)
        self.calls.append(("syscall", nr_val))
        if nr_val == 444:
            return 9001
        if nr_val == 445:
            return 0
        if nr_val == 446:
            if self._on_restrict is not None:
                self._on_restrict()
            return 0
        raise AssertionError(f"Unexpected syscall {nr_val}")


def test_landlock_exec_dry_run_reports_in_process_script(tmp_path: Path):
    plan_file = _write_plan(
        tmp_path,
        "plan.json",
        {"abi": 3, "handled_access_fs": ["READ_FILE", "READ_DIR"], "rules": []},
    )
    script = tmp_path / "replay.py"
    script.write_text("print('[]')\n", encoding="utf-8")
    env = {**os.environ, "PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src")}
    proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "sandbox_verify.oracle.landlock_exec",
            "--plan-file",
            str(plan_file),
            "--in-process-script",
            str(script),
            "--dry-run",
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    summary = json.loads(proc.stdout)
    assert summary["mode"] == "dry_run"
    assert summary["in_process_script"] == str(script)
    assert summary["command"] == []
    assert summary["preload_modules"] == list(llexec.REPLAY_PRELOAD_MODULES)
    assert "json" in summary["preload_modules"]
    assert "os" in summary["preload_modules"]


def test_landlock_exec_in_process_script_runs_omitted_plan_without_syscalls(
    tmp_path: Path, capsys
):
    """Bug 4: a `ruleset_omitted` plan runs the driver with no kernel calls."""
    plan = {
        "abi": 3,
        "handled_access_fs": 0,
        "rules": [],
        "ruleset_omitted": True,
        "omitted_reason": "openshell_empty_policy_ok_none",
    }
    plan_file = _write_plan(tmp_path, "omitted.json", plan)
    with materialize_case(_sample_case()) as fixture:
        rc = llexec.main(
            [
                "--plan-file",
                str(plan_file),
                "--in-process-script",
                str(fixture.replay_script),
            ]
        )
        captured = capsys.readouterr()
        assert rc == 0, captured.err
        outcomes = _outcomes_from_stdout(captured.out)
        assert [(o.index, o.op, o.ok) for o in outcomes] == [
            (0, "open_read", True),
            (1, "create_file", True),
        ]
        assert outcomes[0].read_preview == "hello\n"
        # Fail-open means the trace really executed against the fixture.
        assert (fixture.workspace / "out.txt").read_text(encoding="utf-8") == "written\n"
        enforcement = json.loads(captured.err.strip().splitlines()[-1])["enforcement"]
        assert enforcement == {
            "applied": False,
            "ruleset_omitted": True,
            "omitted_reason": "openshell_empty_policy_ok_none",
            "abi": 3,
            "handled_access_fs": llexec.fs_mask_for_abi(3),
            "rules_added": 0,
        }


def test_landlock_exec_in_process_applies_empty_deny_all_ruleset(capsys):
    """Bug 4: `rules=[]` installs the ruleset, then still runs the driver."""
    libc = _RecordingLibc()
    plan = {
        "abi": 3,
        "handled_access_fs": ["READ_FILE", "READ_DIR", "WRITE_FILE", "MAKE_REG"],
        "rules": [],
    }
    with materialize_case(_sample_case()) as fixture:
        enforcement = llexec.execute_script_in_process(
            fixture.replay_script,
            plan,
            platform_name="Linux",
            arch="x86_64",
            libc=libc,
            opener=lambda path, flags: pytest.fail("deny-all opens no rule path"),
            closer=lambda fd: None,
        )
        captured = capsys.readouterr()

    assert enforcement["applied"] is True
    assert enforcement["ruleset_omitted"] is False
    assert enforcement["rules_added"] == 0
    # prctl(PR_SET_NO_NEW_PRIVS) -> create_ruleset -> restrict_self, no add_rule.
    assert libc.calls == [("prctl", 38), ("syscall", 444), ("syscall", 446)]
    outcomes = _outcomes_from_stdout(captured.out)
    assert [o.ok for o in outcomes] == [True, True]


def test_landlock_exec_loads_driver_before_restricting(capsys):
    """Bug 4 ordering: the driver survives losing read access at restrict time."""
    state: dict[str, Path] = {}

    def hide_script() -> None:
        script = state["script"]
        script.rename(script.with_name("replay.py.gone"))

    libc = _RecordingLibc(on_restrict=hide_script)
    with materialize_case(_sample_case()) as fixture:
        state["script"] = fixture.replay_script
        enforcement = llexec.execute_script_in_process(
            fixture.replay_script,
            {"abi": 3, "rules": []},
            platform_name="Linux",
            arch="x86_64",
            libc=libc,
            opener=lambda path, flags: 0,
            closer=lambda fd: None,
        )
        captured = capsys.readouterr()
        assert not fixture.replay_script.exists(), "the driver file was not hidden"

    assert enforcement["applied"] is True
    assert ("syscall", 446) in libc.calls
    outcomes = _outcomes_from_stdout(captured.out)
    assert [o.ok for o in outcomes] == [True, True]


def test_landlock_exec_preload_covers_every_replay_driver_import():
    """Bug 4: the preload list keeps up with the generated driver's imports."""
    case = _sample_case()
    with materialize_case(case) as fixture:
        source = fixture.replay_script.read_text(encoding="utf-8")
    imported: set[str] = set()
    for line in source.splitlines():
        stripped = line.strip()
        if stripped.startswith("import "):
            imported |= {n.strip().split(".")[0] for n in stripped[7:].split(",")}
        elif stripped.startswith("from ") and " import " in stripped:
            imported.add(stripped[5:].split(" import ")[0].strip().split(".")[0])
    assert imported
    assert imported <= set(llexec.REPLAY_PRELOAD_MODULES), (
        f"replay driver imports {sorted(imported - set(llexec.REPLAY_PRELOAD_MODULES))} "
        "which landlock_exec does not preload"
    )
    assert llexec.preload_replay_modules(sorted(imported)) == sorted(imported)


def test_landlock_exec_in_process_script_input_guards(tmp_path: Path, capsys):
    plan_file = _write_plan(tmp_path, "plan.json", {"abi": 3, "rules": []})

    missing = llexec.main(
        ["--plan-file", str(plan_file), "--in-process-script", str(tmp_path / "nope.py")]
    )
    assert missing == 2
    assert "script error" in capsys.readouterr().err

    both = llexec.main(
        [
            "--plan-file",
            str(plan_file),
            "--in-process-script",
            str(tmp_path / "nope.py"),
            "--",
            "/bin/true",
        ]
    )
    assert both == 2
    assert "cannot be combined with a command" in capsys.readouterr().err

    # A real ruleset still refuses to run off-Linux rather than guessing.
    script = tmp_path / "replay.py"
    script.write_text("print('[]')\n", encoding="utf-8")
    off_platform = llexec.main(
        [
            "--plan-file",
            str(_write_plan(tmp_path, "real.json", {"abi": 3, "rules": []})),
            "--in-process-script",
            str(script),
        ]
    )
    err = capsys.readouterr().err
    if sys.platform == "linux":  # pragma: no cover - host dependent
        assert off_platform in (0, 126)
    else:
        assert off_platform == 71
        assert "platform_unsupported" in err


def test_execute_oracle_case_landlock_live_hands_over_the_driver_source():
    """Bug 4 end-to-end: the live argv never exec's a post-restriction command."""
    captured: dict = {}

    def mock_runner(argv, **kwargs):
        captured["argv"] = list(argv)
        rows = [StepOutcome(0, "open_read", False, errno_name="EACCES", error="denied").to_dict()]
        return SimpleNamespace(returncode=0, stdout=json.dumps(rows), stderr="")

    case = _sample_case(
        backend_spec=BackendExecSpec(
            "landlock",
            landlock_config={"abi": 3, "handled_access_fs": ["READ_FILE"], "rules": []},
        ),
        steps=(TraceStep("open_read", "{WS}/README.txt"),),
    )
    res = lexec.execute_oracle_case(
        case, mode="live", platform_name="Linux", subprocess_runner=mock_runner
    )
    argv = captured["argv"]
    assert argv[0] == sys.executable
    assert argv[1:3] == ["-m", "sandbox_verify.oracle.landlock_exec"]
    assert argv[3] == "--plan-file"
    assert argv[5] == "--in-process-script"
    assert Path(argv[6]).name == "replay.py"
    assert len(argv) == 7
    assert "--" not in argv
    assert res.exit_code == 0
    assert [s.errno_name for s in res.step_outcomes] == ["EACCES"]
