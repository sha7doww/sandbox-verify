"""Run the synthetic evaluation and write the requested paper artifacts."""

from __future__ import annotations

import argparse
from collections.abc import Sequence
from pathlib import Path

from .complexity import evaluate_corpus
from .corpus import build_benchmark_corpus
from .parser_bench import run_parser_benchmarks
from .tables import EvaluationReport, render_json, render_latex, render_markdown

_OUTPUTS = {
    "json": ("eval-report.json", render_json),
    "md": ("eval-tables.md", render_markdown),
    "tex": ("eval-tables.tex", render_latex),
}


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--format", choices=(*_OUTPUTS, "all"), default="all")
    parser.add_argument("--from-json", type=Path, help="Reuse a saved report without remeasuring")
    args = parser.parse_args(argv)

    if args.from_json:
        report = EvaluationReport.from_json(args.from_json.read_text(encoding="utf-8"))
    else:
        corpus = build_benchmark_corpus()
        report = EvaluationReport(
            corpus=corpus, complexity=evaluate_corpus(corpus), parsers=run_parser_benchmarks(),
        )
    args.out_dir.mkdir(parents=True, exist_ok=True)
    for fmt, (filename, render) in _OUTPUTS.items():
        if args.format in (fmt, "all"):
            (args.out_dir / filename).write_text(render(report), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
