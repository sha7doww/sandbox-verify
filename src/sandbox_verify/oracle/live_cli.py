"""CLI for running live/offline conformance suites and emitting host bundles.

Usage examples:
  PYTHONPATH=src python -m sandbox_verify.oracle.live_cli --suite all --mode dry_run --out report.json
  PYTHONPATH=src python -m sandbox_verify.oracle.live_cli --emit-bundles ./bundles
  PYTHONPATH=src python -m sandbox_verify.oracle.live_cli --batch ./bundles/macos-conformance-bundle.json --mode dry_run --out report.json
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

from .conformance import build_conformance_suite
from .live_executor import execute_batch, summarize_results
from .schema import OracleCase

__all__ = [
    "emit_conformance_bundles",
    "load_case_bundle",
    "main",
]


def load_case_bundle(path: Path, output: Path | None = None) -> list[OracleCase]:
    """Load one or more ``OracleCase`` records from a bundle file or directory."""
    if path.is_dir():
        files = sorted(
            p
            for p in path.glob("*.json")
            if p.is_file() and p.name != "manifest.json"
        )
        if output is not None:
            files = [p for p in files if p.resolve() != output.resolve()]
    else:
        if output is not None and output.exists() and path.samefile(output):
            raise ValueError("the report would overwrite the input bundle file")
        files = [path]

    cases: list[OracleCase] = []
    for source in files:
        data = json.loads(source.read_text(encoding="utf-8"))
        if isinstance(data, dict) and "cases" in data:
            records = data["cases"]
            if not isinstance(records, list):
                raise ValueError(f"'cases' in {source} must be an array")
        elif isinstance(data, list):
            records = data
        elif isinstance(data, dict):
            records = [data]
        else:
            raise ValueError(f"unsupported bundle JSON in {source}")
        cases.extend(OracleCase.from_dict(record) for record in records)

    if not cases:
        raise ValueError("no oracle cases found")
    return cases


def emit_conformance_bundles(
    out_dir: Path,
    *,
    targets_root: str | Path | None = None,
) -> dict[str, Any]:
    """Write standalone macOS and Linux conformance bundles plus ``manifest.json``."""
    out_dir.mkdir(parents=True, exist_ok=True)
    macos_cases = build_conformance_suite("macos", targets_root=targets_root)
    linux_cases = build_conformance_suite("linux", targets_root=targets_root)

    bundles_meta: dict[str, dict[str, Any]] = {}
    for suite_name, target_platform, filename, suite_cases in (
        ("macos", "Darwin", "macos-conformance-bundle.json", macos_cases),
        ("linux", "Linux", "linux-conformance-bundle.json", linux_cases),
    ):
        bundle_payload = {
            "schema_version": 1,
            "suite": suite_name,
            "target_platform": target_platform,
            "case_count": len(suite_cases),
            "cases": [case.to_dict() for case in suite_cases],
        }
        bundle_path = out_dir / filename
        bundle_path.write_text(
            json.dumps(bundle_payload, sort_keys=True, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        bundles_meta[suite_name] = {
            "file": filename,
            "target_platform": target_platform,
            "case_count": len(suite_cases),
            "backends": sorted({case.backend_spec.backend for case in suite_cases}),
            "case_ids": [case.case_id for case in suite_cases],
        }

    manifest = {
        "schema_version": 1,
        "total_cases": len(macos_cases) + len(linux_cases),
        "bundles": bundles_meta,
    }
    manifest_path = out_dir / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, sort_keys=True, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return manifest


def _write_json_output(payload: dict[str, Any], out_path: Path | None) -> None:
    text = json.dumps(payload, sort_keys=True, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m sandbox_verify.oracle.live_cli",
        description="Run compiler-conformance suites or emit standalone host bundles.",
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--suite",
        choices=("macos", "linux", "all"),
        help="Build and evaluate a conformance suite.",
    )
    source.add_argument(
        "--batch",
        type=Path,
        help="Load and evaluate a JSON bundle file, array, or directory.",
    )
    source.add_argument(
        "--emit-bundles",
        type=Path,
        help="Write standalone macOS/Linux conformance bundles and manifest.json to a directory.",
    )
    parser.add_argument(
        "--mode",
        choices=("dry_run", "unconfined_check", "live"),
        default="dry_run",
        help="Execution mode (default: dry_run).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        help="Write JSON output report to this path instead of stdout.",
    )
    parser.add_argument(
        "--keep-temp",
        action="store_true",
        help="Retain materialized temporary fixture directories.",
    )
    parser.add_argument(
        "--timeout-s",
        type=float,
        default=30.0,
        help="Per-case execution timeout in seconds.",
    )
    parser.add_argument(
        "--targets-root",
        type=Path,
        default=None,
        help="Optional override for pinned target repositories root.",
    )
    parser.add_argument(
        "--platform",
        dest="platform_name",
        type=str,
        default=None,
        help="Optional OS platform override (e.g. Darwin or Linux).",
    )
    args = parser.parse_args(argv)

    try:
        if args.emit_bundles is not None:
            manifest = emit_conformance_bundles(
                args.emit_bundles,
                targets_root=args.targets_root,
            )
            _write_json_output(manifest, args.out)
            return 0

        if args.suite is not None:
            cases = build_conformance_suite(
                args.suite,
                targets_root=args.targets_root,
            )
        else:
            cases = load_case_bundle(args.batch, output=args.out)

        results = execute_batch(
            cases,
            mode=args.mode,
            keep_temp=args.keep_temp,
            timeout_s=args.timeout_s,
            platform_name=args.platform_name,
        )
        report = {
            "schema_version": 1,
            "mode": args.mode,
            "summary": summarize_results(results),
            "results": [result.to_dict() for result in results],
        }
        _write_json_output(report, args.out)
        return 0
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
        parser.error(str(exc))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
