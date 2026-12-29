"""Live and offline execution harness for macOS SBPL, Linux bwrap, and Landlock cases.

Assembles concrete command vectors from materialized fixtures, checks OS
compatibility before spawning any backend binary, captures before/after tree
snapshots, parses per-step JSON observations, and summarizes conformance and
before-vs-after hardening divergences.
"""

from __future__ import annotations

from dataclasses import replace
import json
import math
import os
from pathlib import Path
import platform
import subprocess
import sys
import time
from typing import Any, Callable, Iterable

from .landlock_exec import normalize_exec_plan
from .landlock_helper import build_landlock_plan
from .materializer import MaterializedCase, materialize_case, snapshot_tree
from .schema import BackendExecSpec, OracleCase, OracleResult, StepOutcome

_BACKEND_PLATFORMS: dict[str, str] = {
    "sbpl": "Darwin",
    "bwrap": "Linux",
    "landlock": "Linux",
}

_SRC_ROOT = str(Path(__file__).resolve().parents[2])

# Restrictive macOS profiles grant read under /Library/Developer/CommandLineTools
# and /usr but never under $HOME, so a virtualenv interpreter cannot be exec'd
# inside them. Moreover, /usr/bin/python3 is Apple's `xcrun` shim, which exits 1
# ("xcode-select: error") under minimal profiles unless developer-tools metadata
# is readable. Preferring the real Apple-signed CLT Python3 binary bypasses the
# `xcrun` shim entirely; the driver is stdlib-only (`-I -S`), and /usr/bin/python3
# remains the fallback when CLT is absent.
_DARWIN_CLT_PYTHON = (
    "/Library/Developer/CommandLineTools/Library/Frameworks/Python3.framework"
    "/Versions/Current/bin/python3"
)
_DARWIN_SYSTEM_PYTHON = "/usr/bin/python3"

__all__ = [
    "assemble_live_argv",
    "build_landlock_plan",
    "default_python_exe",
    "execute_batch",
    "execute_oracle_case",
    "sbpl_replay_read_grant",
    "summarize_results",
]


def default_python_exe(backend: str) -> str:
    """Pick an interpreter that the backend's own policy can actually execute.

    ``sys.executable`` is the project virtualenv, which lives under the user
    home directory. Every macOS SBPL profile that denies read by default
    (gemini-cli, codex platform defaults) denies reads under ``$HOME``, so
    ``sandbox-exec`` fails with ``execvp() ... Operation not permitted`` (exit
    71) before the replay driver ever starts. Meanwhile, ``/usr/bin/python3``
    on macOS is Apple's ``xcrun`` shim, which fails with ``xcode-select: error``
    when Command Line Tools paths are not visible. Preferring the real
    Apple-signed CLT Python3 binary directly avoids the shim while running the
    stdlib-only replay driver under ``-I -S``.

    ``sbpl`` only ever executes on Darwin, so no platform probe is needed; the
    fallback chain keeps hosts without CLT or a system interpreter working.
    """
    if backend == "sbpl":
        for candidate in (_DARWIN_CLT_PYTHON, _DARWIN_SYSTEM_PYTHON):
            if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
                return candidate
    return sys.executable


def _escape_sbpl_string(value: str) -> str:
    return value.replace("\\", "\\\\").replace('"', '\\"')


def sbpl_replay_read_grant(replay_script: Path) -> str:
    """Render a read grant covering exactly the harness replay driver.

    ``materialize_case`` writes ``replay.py`` as a *sibling* of the fixture
    root, so a profile that only grants read inside its own roots cannot open
    it and the interpreter dies at startup. The grant below is a single
    ``literal`` for one harness-generated file that lies outside the fixture
    root, is named by no trace step and no ``check_path``, and holds no
    policy-relevant data, so it cannot relax any rule covering ``{WS}``,
    ``{TMP}``, ``{ROOT}``, or a protected canary.
    """
    literal = _escape_sbpl_string(str(replay_script))
    return (
        "\n; sandbox-verify harness: read the replay driver only (outside the fixture root).\n"
        f'(allow file-read* file-test-existence (literal "{literal}"))\n'
    )


def _validate_spec(spec: BackendExecSpec) -> BackendExecSpec:
    if spec.backend == "sbpl":
        if not spec.sbpl_profile:
            raise ValueError("sbpl requires sbpl_profile")
        return spec
    if spec.backend == "bwrap":
        if spec.bwrap_argv is None:
            raise ValueError("bwrap requires bwrap_argv")
        return spec
    if spec.backend == "landlock":
        if spec.landlock_config is None:
            raise ValueError("landlock requires landlock_config")
        normalized = normalize_exec_plan(spec.landlock_config)
        return replace(spec, landlock_config=normalized)
    return spec


def _clean_bwrap_args(raw_argv: list[str]) -> list[str]:
    """Strip any leading bwrap binary name and trailing `-- <placeholder cmd>`."""
    args = list(raw_argv)
    if args and Path(args[0]).name == "bwrap":
        args = args[1:]
    if "--" in args:
        args = args[: args.index("--")]
    return args


def assemble_live_argv(
    fixture: MaterializedCase,
    *,
    python_exe: str | None = None,
) -> list[str]:
    """Assemble the exact executable command argv for a materialized fixture.

    Writes ``_profile.sb`` (for SBPL) or ``_landlock_plan.json`` (for Landlock)
    inside ``fixture.root`` so arbitrary profile sizes and quoting are handled
    cleanly without shell escaping.

    When ``python_exe`` is omitted the interpreter is chosen per backend by
    :func:`default_python_exe`; pass it explicitly to pin one.
    """
    spec = _validate_spec(fixture.backend_spec)
    interpreter = python_exe if python_exe is not None else default_python_exe(spec.backend)
    replay_cmd = [interpreter, "-I", "-S", str(fixture.replay_script)]

    if spec.backend == "sbpl":
        assert spec.sbpl_profile is not None
        profile_path = fixture.root / "_profile.sb"
        profile_path.write_text(
            spec.sbpl_profile + sbpl_replay_read_grant(fixture.replay_script),
            encoding="utf-8",
        )
        return ["/usr/bin/sandbox-exec", "-f", str(profile_path), *replay_cmd]

    if spec.backend == "bwrap":
        assert spec.bwrap_argv is not None
        cleaned = _clean_bwrap_args(spec.bwrap_argv)
        # Profiles that carry `--tmpfs /tmp` shadow the host-side replay driver,
        # which materializes as a sibling of the fixture root (commonly under
        # /tmp on Linux). Re-binding that one file read-only at its own path,
        # after every profile mount and before the separator, restores it
        # without touching any {WS}/{TMP} mount the profile installed.
        replay_bind = ["--ro-bind", str(fixture.replay_script), str(fixture.replay_script)]
        return ["bwrap", *cleaned, *replay_bind, "--", *replay_cmd]

    if spec.backend == "landlock":
        assert spec.landlock_config is not None
        plan_path = fixture.root / "_landlock_plan.json"
        plan_path.write_text(
            json.dumps(spec.landlock_config, sort_keys=True, indent=2) + "\n",
            encoding="utf-8",
        )
        # `landlock_restrict_self` also restricts execute and read for the
        # restricting process, so a post-restriction `execvp` of the
        # interpreter dies with EACCES. Hand the driver over as source instead:
        # landlock_exec loads and compiles it, then enforces, then runs it
        # in-process, so every trace step meets the real kernel ruleset.
        return [
            interpreter,
            "-m",
            "sandbox_verify.oracle.landlock_exec",
            "--plan-file",
            str(plan_path),
            "--in-process-script",
            str(fixture.replay_script),
        ]

    return replay_cmd


def _decode_stream(data: str | bytes | None) -> str:
    if data is None:
        return ""
    if isinstance(data, bytes):
        return data.decode("utf-8", errors="replace")
    return str(data)


def _parse_step_outcomes(stdout: str) -> tuple[list[StepOutcome], str | None]:
    text = stdout.strip()
    if not text:
        return [], None
    candidates = [text]
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if len(lines) > 1:
        candidates.append(lines[-1])
    last_error: str | None = None
    for candidate in candidates:
        try:
            payload = json.loads(candidate)
        except json.JSONDecodeError as exc:
            last_error = str(exc)
            continue
        if isinstance(payload, list):
            try:
                return [StepOutcome.from_dict(item) for item in payload], None
            except (TypeError, ValueError) as exc:
                last_error = str(exc)
    return [], last_error


def _build_env(spec: BackendExecSpec, *, include_pythonpath: bool) -> dict[str, str]:
    env = dict(os.environ)
    if spec.extra_env:
        env.update(spec.extra_env)
    if include_pythonpath:
        existing = env.get("PYTHONPATH", "")
        parts = [p for p in existing.split(os.pathsep) if p] if existing else []
        if _SRC_ROOT not in parts:
            parts.insert(0, _SRC_ROOT)
        env["PYTHONPATH"] = os.pathsep.join(parts)
    return env


def execute_oracle_case(
    case: OracleCase,
    *,
    mode: str = "dry_run",
    keep_temp: bool = False,
    timeout_s: float = 30,
    subprocess_runner: Callable[..., Any] = subprocess.run,
    platform_name: str | None = None,
    python_exe: str | None = None,
) -> OracleResult:
    """Execute or dry-run one oracle case.

    Modes:
    - ``dry_run``: materializes F0, validates backend spec, assembles the exact
      ``command_argv``, captures ``before_snapshot``, and returns without
      spawning any subprocess.
    - ``unconfined_check``: runs the local replay script directly without any OS
      sandbox wrapper.
    - ``live``: verifies OS compatibility for the backend, invokes
      ``subprocess_runner`` with the assembled ``command_argv``, parses JSON
      step outcomes (tolerating non-zero exit when the kernel blocks startup or
      a step), and records before/after filesystem snapshots.

    ``python_exe`` defaults to :func:`default_python_exe` for the resolved
    backend, which keeps ``unconfined`` replays on ``sys.executable`` while
    giving SBPL an interpreter its own profile is allowed to execute.
    """
    if mode not in ("dry_run", "unconfined_check", "live"):
        raise ValueError(f"unsupported execution mode {mode!r}")
    if not math.isfinite(timeout_s) or timeout_s <= 0:
        raise ValueError("timeout_s must be positive and finite")

    plat = platform_name if platform_name is not None else platform.system()
    start = time.perf_counter()

    with materialize_case(case, keep_temp=keep_temp) as fixture:
        if mode == "unconfined_check":
            unconfined_fixture = replace(fixture, backend_spec=BackendExecSpec("unconfined"))
            command_argv = assemble_live_argv(unconfined_fixture, python_exe=python_exe)
            before = snapshot_tree(fixture.root)
            rendered_spec: BackendExecSpec | None = None
            backend = "unconfined"
            env = None
        else:
            rendered_spec = _validate_spec(fixture.backend_spec)
            validated_fixture = replace(fixture, backend_spec=rendered_spec)
            command_argv = assemble_live_argv(validated_fixture, python_exe=python_exe)
            before = snapshot_tree(fixture.root)
            backend = rendered_spec.backend
            env = _build_env(rendered_spec, include_pythonpath=(backend == "landlock"))

        if mode == "dry_run":
            return OracleResult(
                case_id=case.case_id,
                backend=backend,
                mode="dry_run",
                platform_sys=plat,
                command_argv=command_argv,
                exit_code=None,
                step_outcomes=[],
                before_snapshot=before,
                after_snapshot=before,
                stdout="",
                stderr="",
                duration_ms=(time.perf_counter() - start) * 1000.0,
                fixture_root=str(fixture.root) if keep_temp else None,
                rendered_spec=rendered_spec,
            )

        if mode == "live":
            required_os = _BACKEND_PLATFORMS.get(backend)
            if required_os is not None and plat != required_os:
                return OracleResult(
                    case_id=case.case_id,
                    backend=backend,
                    mode="live",
                    platform_sys=plat,
                    command_argv=command_argv,
                    exit_code=None,
                    step_outcomes=[],
                    before_snapshot=before,
                    after_snapshot=before,
                    stdout="",
                    stderr=(
                        f"platform_unsupported: backend {backend!r} requires "
                        f"{required_os}, got {plat}"
                    ),
                    duration_ms=(time.perf_counter() - start) * 1000.0,
                    fixture_root=str(fixture.root) if keep_temp else None,
                    rendered_spec=rendered_spec,
                )

        run_kwargs: dict[str, Any] = {
            "cwd": fixture.root,
            "stdin": subprocess.DEVNULL,
            "capture_output": True,
            "timeout": timeout_s,
            "check": False,
            "encoding": "utf-8",
            "errors": "replace",
        }
        if env is not None:
            run_kwargs["env"] = env

        try:
            proc = subprocess_runner(command_argv, **run_kwargs)
        except subprocess.TimeoutExpired as exc:
            stdout = _decode_stream(exc.stdout)
            stderr = _decode_stream(exc.stderr)
            suffix = f"Oracle execution timed out after {timeout_s} seconds"
            stderr = f"{stderr}\n{suffix}" if stderr else suffix
            after = snapshot_tree(fixture.root)
            return OracleResult(
                case_id=case.case_id,
                backend=backend,
                mode="live",
                platform_sys=plat,
                command_argv=command_argv,
                exit_code=124,
                step_outcomes=[],
                before_snapshot=before,
                after_snapshot=after,
                stdout=stdout,
                stderr=stderr,
                duration_ms=(time.perf_counter() - start) * 1000.0,
                fixture_root=str(fixture.root) if keep_temp else None,
                rendered_spec=rendered_spec,
            )

        stdout = _decode_stream(getattr(proc, "stdout", ""))
        stderr = _decode_stream(getattr(proc, "stderr", ""))
        exit_code = int(proc.returncode)
        outcomes, parse_err = _parse_step_outcomes(stdout)
        if exit_code == 0 and parse_err and not outcomes and case.steps:
            note = f"step_outcomes parse warning: {parse_err}"
            stderr = f"{stderr}\n{note}" if stderr else note
        after = snapshot_tree(fixture.root)

        return OracleResult(
            case_id=case.case_id,
            backend=backend,
            mode="live",
            platform_sys=plat,
            command_argv=command_argv,
            exit_code=exit_code,
            step_outcomes=outcomes,
            before_snapshot=before,
            after_snapshot=after,
            stdout=stdout,
            stderr=stderr,
            duration_ms=(time.perf_counter() - start) * 1000.0,
            fixture_root=str(fixture.root) if keep_temp else None,
            rendered_spec=rendered_spec,
        )


def execute_batch(
    cases: Iterable[OracleCase],
    *,
    mode: str = "dry_run",
    keep_temp: bool = False,
    timeout_s: float = 30,
    subprocess_runner: Callable[..., Any] = subprocess.run,
    platform_name: str | None = None,
    python_exe: str | None = None,
) -> list[OracleResult]:
    """Evaluate a sequence of oracle cases in order with isolated fixtures."""
    return [
        execute_oracle_case(
            case,
            mode=mode,
            keep_temp=keep_temp,
            timeout_s=timeout_s,
            subprocess_runner=subprocess_runner,
            platform_name=platform_name,
            python_exe=python_exe,
        )
        for case in cases
    ]


def _outcome_signature(result: OracleResult) -> tuple[Any, ...]:
    steps_sig = tuple((s.index, s.op, s.ok, s.errno_name) for s in result.step_outcomes)
    mutated = result.before_snapshot != result.after_snapshot
    return (result.mode, result.exit_code, steps_sig, mutated)


def summarize_results(results: Iterable[OracleResult]) -> dict[str, Any]:
    """Compute conformance pass, block, and before-vs-after divergence counts."""
    items = list(results)
    by_mode: dict[str, int] = {}
    by_backend: dict[str, int] = {}

    executed = 0
    dry_run = 0
    platform_unsupported = 0
    timed_out = 0
    startup_blocked = 0
    pass_count = 0
    block_count = 0
    snapshot_mutated = 0

    by_id: dict[str, OracleResult] = {}
    for res in items:
        by_id[res.case_id] = res
        by_mode[res.mode] = by_mode.get(res.mode, 0) + 1
        by_backend[res.backend] = by_backend.get(res.backend, 0) + 1

        if res.mode == "dry_run":
            dry_run += 1
            continue

        if res.exit_code is None and res.stderr.startswith("platform_unsupported:"):
            platform_unsupported += 1
            continue

        if res.exit_code is not None:
            executed += 1

        if res.before_snapshot != res.after_snapshot:
            snapshot_mutated += 1

        is_timeout = res.exit_code == 124 and "timed out" in res.stderr.lower()
        if is_timeout:
            timed_out += 1
            block_count += 1
            continue

        if res.exit_code not in (None, 0) and not res.step_outcomes:
            startup_blocked += 1
            block_count += 1
            continue

        if any(not step.ok for step in res.step_outcomes):
            block_count += 1
        elif res.exit_code == 0:
            pass_count += 1
        else:
            block_count += 1

    pairs: list[dict[str, Any]] = []
    divergence_count = 0
    for case_id in sorted(by_id):
        if not case_id.endswith("_before"):
            continue
        base_id = case_id[: -len("_before")]
        after_id = f"{base_id}_after"
        if after_id not in by_id:
            continue
        before_res = by_id[case_id]
        after_res = by_id[after_id]
        diverged = _outcome_signature(before_res) != _outcome_signature(after_res)
        if diverged:
            divergence_count += 1
        pairs.append(
            {
                "base_id": base_id,
                "before_case_id": case_id,
                "after_case_id": after_id,
                "diverged": diverged,
                "before_exit_code": before_res.exit_code,
                "after_exit_code": after_res.exit_code,
                "before_ok_steps": sum(1 for s in before_res.step_outcomes if s.ok),
                "after_ok_steps": sum(1 for s in after_res.step_outcomes if s.ok),
                "before_blocked_steps": sum(1 for s in before_res.step_outcomes if not s.ok),
                "after_blocked_steps": sum(1 for s in after_res.step_outcomes if not s.ok),
                "before_mutated": before_res.before_snapshot != before_res.after_snapshot,
                "after_mutated": after_res.before_snapshot != after_res.after_snapshot,
            }
        )

    return {
        "total": len(items),
        "by_mode": dict(sorted(by_mode.items())),
        "by_backend": dict(sorted(by_backend.items())),
        "dry_run_count": dry_run,
        "executed_count": executed,
        "platform_unsupported_count": platform_unsupported,
        "timed_out_count": timed_out,
        "startup_blocked_count": startup_blocked,
        "pass_count": pass_count,
        "block_count": block_count,
        "snapshot_mutated_count": snapshot_mutated,
        "paired_count": len(pairs),
        "divergence_count": divergence_count,
        "pairs": pairs,
    }
