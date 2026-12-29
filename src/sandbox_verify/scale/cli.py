"""Run RQ4 or replay a saved report without importing the solver."""

from __future__ import annotations

import argparse
from pathlib import Path

from .plots_data import ScaleReport, write_artifacts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True, help="Directory for the seven files")
    parser.add_argument("--from-json", type=Path, help="Regenerate all files from saved data")
    parser.add_argument("--quick", action="store_true",
                        help="Use one paired trial, up to 25 rules and k=1 for S4 (ignored on replay)")
    args = parser.parse_args(argv)
    if args.from_json:
        report = ScaleReport.from_json(args.from_json.read_text(encoding="utf-8"))
    else:
        from .bench import run_suite

        report = run_suite(quick=args.quick)
    write_artifacts(report, args.out_dir)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
