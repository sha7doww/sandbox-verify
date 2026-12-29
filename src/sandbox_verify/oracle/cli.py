"""Command-line interface for offline previews and local POSIX fixture checks."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .runner import report_json, run_batch
from .schema import OracleCase


def _read_cases(path: Path, batch: bool, output: Path | None) -> list[OracleCase]:
    if batch and path.is_dir():
        files = sorted(p for p in path.glob("*.json") if p.is_file())
        if output is not None:
            files = [p for p in files if p.resolve() != output.resolve()]
    else:
        if output is not None and output.exists() and path.samefile(output):
            raise ValueError("the report would overwrite the input case file")
        files = [path]
    cases = []
    for source in files:
        data = json.loads(source.read_text(encoding="utf-8"))
        if batch and isinstance(data, dict) and "cases" in data:
            data = data["cases"]
        records = data if batch and isinstance(data, list) else [data]
        cases.extend(OracleCase.from_dict(record) for record in records)
    if not cases:
        raise ValueError("no cases found")
    return cases


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--case", type=Path, help="one case as a JSON object")
    inputs.add_argument("--batch", type=Path, help="a JSON array or directory of JSON files")
    parser.add_argument("--mode", choices=("dry_run", "unconfined_check", "live"),
                        default="dry_run", help="live backend execution is unavailable")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--keep-temp", action="store_true", help="retain each fixture and program")
    parser.add_argument("--timeout-s", type=float, default=30)
    args = parser.parse_args(argv)
    try:
        cases = _read_cases(args.case or args.batch, args.batch is not None, args.out)
        results = run_batch(cases, args.mode, args.keep_temp, args.timeout_s)
        text = report_json(results[0] if args.case else results)
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(text, encoding="utf-8")
        else:
            sys.stdout.write(text)
        return int(any(result.exit_code not in (None, 0) for result in results))
    except (OSError, ValueError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
