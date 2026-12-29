"""Validate fixture descriptions offline or check them on a local POSIX tree."""

from __future__ import annotations

import json
import math
import platform
import subprocess
import sys
import time
from dataclasses import replace
from typing import Iterable

from .landlock_helper import build_landlock_plan
from .materializer import materialize_case, snapshot_tree
from .schema import BackendExecSpec, OracleCase, OracleResult, StepOutcome


def _preview(spec: BackendExecSpec) -> BackendExecSpec:
    if spec.backend == "sbpl" and not spec.sbpl_profile:
        raise ValueError("sbpl requires sbpl_profile")
    if spec.backend == "bwrap" and spec.bwrap_argv is None:
        raise ValueError("bwrap requires bwrap_argv")
    if spec.backend == "landlock":
        if spec.landlock_config is None:
            raise ValueError("landlock requires landlock_config")
        return replace(spec, landlock_config=build_landlock_plan(spec.landlock_config))
    return spec


def _local_check(argv, root, steps, timeout_s):
    try:
        process = subprocess.run(
            argv, cwd=root, stdin=subprocess.DEVNULL, capture_output=True,
            timeout=timeout_s, check=False, encoding="utf-8", errors="replace",
        )
    except subprocess.TimeoutExpired as exc:
        out = (exc.stdout or b"").decode("utf-8", "replace")
        err = (exc.stderr or b"").decode("utf-8", "replace")
        return 124, [], out, err + f"\nLocal replay timed out after {timeout_s} seconds"
    outcomes = []
    if process.returncode == 0:
        rows = json.loads(process.stdout)
        outcomes = [StepOutcome.from_dict(row) for row in rows]
        if [(row.index, row.op) for row in outcomes] != list(enumerate(s.op for s in steps)):
            raise ValueError("replay returned an inconsistent sequence of observations")
    return process.returncode, outcomes, process.stdout, process.stderr


def run_oracle_case(
    case: OracleCase, mode: str = "dry_run", keep_temp: bool = False, timeout_s: float = 30
) -> OracleResult:
    """Return an offline preview or observations from a local, unconfined check.

    A preview of a sandbox configuration contains data only and has no command.
    The process exit status is independent of failures recorded within a trace.
    """
    if mode == "live":
        raise ValueError("live backend execution is unavailable")
    if mode not in ("dry_run", "unconfined_check"):
        raise ValueError(f"unsupported replay mode {mode!r}")
    if not math.isfinite(timeout_s) or timeout_s <= 0:
        raise ValueError("timeout_s must be positive and finite")

    start = time.perf_counter()
    with materialize_case(case, keep_temp) as fixture:
        dry = mode == "dry_run"
        spec = _preview(fixture.backend_spec) if dry else None
        backend = spec.backend if dry else "unconfined"
        argv = []
        if backend == "unconfined":
            argv = [sys.executable, "-I", "-S", str(fixture.replay_script)]
        before = snapshot_tree(fixture.root)
        if dry:
            code, outcomes, stdout, stderr = None, [], "", ""
            after = before
        else:
            code, outcomes, stdout, stderr = _local_check(argv, fixture.root, case.steps, timeout_s)
            after = snapshot_tree(fixture.root)

        return OracleResult(
            case_id=case.case_id, backend=backend, mode=mode,
            platform_sys=platform.system(), command_argv=argv, exit_code=code,
            step_outcomes=outcomes, before_snapshot=before, after_snapshot=after,
            stdout=stdout, stderr=stderr, duration_ms=(time.perf_counter() - start) * 1000,
            fixture_root=str(fixture.root) if keep_temp else None, rendered_spec=spec,
        )


def run_batch(
    cases: Iterable[OracleCase], mode: str = "dry_run", keep_temp: bool = False,
    timeout_s: float = 30,
) -> list[OracleResult]:
    """Evaluate cases in input order. Each receives an independent filesystem."""
    return [run_oracle_case(case, mode, keep_temp, timeout_s) for case in cases]


def report_json(results: OracleResult | list[OracleResult]) -> str:
    data = results.to_dict() if isinstance(results, OracleResult) else [r.to_dict() for r in results]
    return json.dumps(data, sort_keys=True, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
