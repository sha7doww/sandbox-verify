"""Measure policy hardening or prepare a history-free review artifact."""

from __future__ import annotations

import argparse
import re
import sys
from collections.abc import Sequence
from pathlib import Path

from .exporter import export_artifact


def _study(out_dir: Path) -> None:
    from sandbox_verify.eval.tables import EvaluationReport, render_latex, render_markdown

    from .hardening_study import run_hardening_study, to_hardening_metric_rows

    report = run_hardening_study()
    table = EvaluationReport(hardening=to_hardening_metric_rows(report))
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, content in (
        ("hardening-study.json", report.to_json()),
        ("hardening-table.md", render_markdown(table)),
        ("hardening-table.tex", render_latex(table)),
    ):
        (out_dir / name).write_text(content, encoding="utf-8", newline="\n")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    study = commands.add_parser("study", help="Measure the synthetic corpus and render Table 3")
    study.add_argument("--out-dir", type=Path, required=True)
    export = commands.add_parser("export", allow_abbrev=False,
                                 help="Copy allowlisted files passing hygiene checks")
    export.add_argument("--source", type=Path, required=True)
    export.add_argument("--out-dir", type=Path, required=True, help="New or empty directory")
    export.add_argument("--tarball", type=Path, help="New archive path for a clean export")
    export.add_argument("--deny-pattern", action="append", default=[], metavar="REGEX")
    export.add_argument("--required-file", action="append", metavar="PATH",
                        help="Require this relative path in the exported inventory (repeatable)")
    export.add_argument("--extra-host-prefix", action="append", metavar="PREFIX",
                        help="Reject this literal machine-specific prefix (repeatable)")
    export.add_argument("--sanitize-paths", action="store_true",
                        help="Also rewrite local path prefixes outside the pinned manifest")
    policy = export.add_mutually_exclusive_group()
    policy.add_argument("--strict", action="store_true",
                        help="Exit with status 1 on findings (default)")
    policy.add_argument("--allow-findings", action="store_true",
                        help="Return success on findings but withhold affected files and archives")
    args = parser.parse_args(argv)

    if args.command == "study":
        _study(args.out_dir)
        return 0
    try:
        manifest = export_artifact(
            args.source, args.out_dir, tarball=args.tarball, deny_patterns=args.deny_pattern,
            sanitize_paths=args.sanitize_paths, required_files=args.required_file,
            extra_host_prefixes=args.extra_host_prefix,
        )
    except re.error:
        parser.error("Invalid identifier regular expression")
    except (ValueError, OSError) as exc:
        parser.error(f"Export failed ({type(exc).__name__}). Check inputs and output locations.")
    if not manifest.passed:
        print(f"Found {len(manifest.hygiene_findings)} hygiene issues. "
              "Withheld affected files and any archive. See export-manifest.json.", file=sys.stderr)
    return int(not manifest.passed and not args.allow_findings)


if __name__ == "__main__":
    raise SystemExit(main())
