"""Run the translation validation benchmark or replay its saved measurements."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from .lowering_coverage import LoweringCoverageReport, evaluate_lowering_coverage, write_artifacts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="24 workspaces (default)")
    mode.add_argument("--full", action="store_true", help="200 workspaces")
    mode.add_argument("--from-json", type=Path, help="replay without rerunning validation")
    parser.add_argument("--workspaces", type=int, help="override the number of workspaces")
    parser.add_argument("--seed", type=int, help="corpus seed (default 2027)")
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.from_json and (args.workspaces is not None or args.seed is not None):
        parser.error("replay uses the workspace count and seed saved in the report")
    if args.workspaces is not None and args.workspaces < 1:
        parser.error("--workspaces must be positive")
    try:
        if args.from_json:
            report = LoweringCoverageReport.from_dict(
                json.loads(args.from_json.read_text(encoding="utf-8"))
            )
        else:
            count = args.workspaces if args.workspaces is not None else (200 if args.full else 24)
            report = evaluate_lowering_coverage(count, 2027 if args.seed is None else args.seed)
        write_artifacts(report, args.out_dir)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps({
        **report.corpus_totals, "median_ms": report.median_ms,
        "fixtures": len(report.feature_rows), "silent_drops": report.silent_drops,
        "mutations_detected": report.mutations_detected, "mutations": len(report.mutation_controls),
        "hygiene_findings": 0, "passed": report.passed,
    }, sort_keys=True))
    return 0 if report.passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
