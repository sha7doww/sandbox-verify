"""Render a single set of measurements as JSON, GFM and booktabs tables."""

from __future__ import annotations

import json
from collections.abc import Iterator
from dataclasses import asdict, dataclass

from . import TIMING_SAMPLES
from .complexity import ComplexityRow, Distribution, summarize_complexity
from .corpus import BenchmarkPolicy, summarize_corpus
from .parser_bench import (
    HardeningMetricRow,
    KernelEvidenceRecord,
    OracleMetricRow,
    ParserBenchmarkRow,
    VerificationMetricRow,
    validate_oracle_metric,
)

SCHEMA_VERSION = "1.0"


def _oracle_row(data: dict) -> OracleMetricRow:
    if not isinstance(data, dict):
        raise ValueError("expected an oracle row object")
    fields = data.copy()
    try:
        if fields.get("evidence") is not None:
            fields["evidence"] = KernelEvidenceRecord(**fields["evidence"])
        return OracleMetricRow(**fields)
    except TypeError as exc:
        raise ValueError("invalid oracle row or kernel evidence fields") from exc


@dataclass(frozen=True)
class EvaluationReport:
    complexity: tuple[ComplexityRow, ...] = ()
    parsers: tuple[ParserBenchmarkRow, ...] = ()
    corpus: tuple[BenchmarkPolicy, ...] = ()
    verification: tuple[VerificationMetricRow, ...] = ()
    hardening: tuple[HardeningMetricRow, ...] = ()
    oracle: tuple[OracleMetricRow, ...] = ()

    @classmethod
    def from_json(cls, payload: str) -> EvaluationReport:
        """Recover the observed rows. Recompute aggregates when rendering."""
        data = json.loads(payload)
        if data.get("schema_version") != SCHEMA_VERSION:
            raise ValueError("unsupported evaluation schema version")
        return cls(
            corpus=tuple(BenchmarkPolicy.from_dict(p) for p in data["corpus"]),
            complexity=tuple(ComplexityRow(**r) for r in data["complexity"]),
            parsers=tuple(ParserBenchmarkRow(**r) for r in data["parsers"]),
            verification=tuple(VerificationMetricRow(**r) for r in data["verification"]),
            hardening=tuple(HardeningMetricRow(**r) for r in data["hardening"]),
            oracle=tuple(_oracle_row(r) for r in data["oracle"]),
        )


def render_json(report: EvaluationReport) -> str:
    """Retain full-precision measurements and inputs for re-rendering."""
    for row in report.oracle:
        validate_oracle_metric(row)
    data = asdict(report)
    data["schema_version"] = SCHEMA_VERSION
    data["method"] = {
        "timing": f"Median of {TIMING_SAMPLES} wall-clock samples after one warmup (ms)",
        "analysis": "Selector parsing, written depth and exact residual construction",
        "contraction": "One path per residual reachable at depth D_sel + 4, checked separately",
        "p95": "Nearest rank",
        "parse": "SBPL text, bwrap argv and Landlock AST dictionary decoding",
        "ast_nodes": "AST records including profile, flags, filters, modifiers and skipped paths",
        "round_trip": "to_dict, JSON encoding and decoding, from_dict",
    }
    if report.corpus:
        data["corpus_summary"] = summarize_corpus(report.corpus)
    if report.complexity:
        data["complexity_summary"] = summarize_complexity(report.complexity).to_dict()
    return json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n"


@dataclass(frozen=True)
class _Table:
    number: int
    caption: str
    label: str
    columns: str
    headers: tuple[str, ...]
    rows: list[tuple[str, ...]]


def _span(stats: Distribution) -> str:
    return f"{stats.min}–{stats.max}"


def _tables(report: EvaluationReport) -> Iterator[_Table]:
    if report.complexity:
        summary = summarize_complexity(report.complexity)
        groups = [*summary.by_category.items(), ("Overall", summary.overall)]
        yield _Table(
            1, "Benchmark Corpus & Myhill-Nerode Residual Complexity",
            "tab:eval-complexity", "lrrrrr",
            ("Category", "#Benchmarks", "m(P) range", "D_sel(P) range", "|im(R)| range",
             "Median analysis (ms)"),
            [(category, str(group.benchmark_count), _span(group.max_pattern_depth),
              _span(group.d_sel), _span(group.residual_count), f"{group.analysis_ms.median:.3f}")
             for category, group in groups],
        )
    if report.parsers:
        yield _Table(
            2, "Multi-Backend IR Parser Throughput & AST Fidelity. Landlock measures AST decoding.",
            "tab:eval-parsers", "llrrrc",
            ("Backend", "Scale", "Rules/Mounts", "AST nodes", "Parse (ms)", "Round-trip verified"),
            [(row.backend, row.scale, str(row.rule_count), str(row.ast_nodes),
              f"{row.parse_ms:.3f}", "Yes" if row.round_trip_verified else "No")
             for row in report.parsers],
        )
    if report.verification or report.hardening or report.oracle:
        rows = [
            ("Verification", r.benchmark_id, r.backend, r.verdict, f"{r.latency_ms:.3f}")
            for r in report.verification
        ]
        for r in report.hardening:
            unit = "rule" if r.rules_changed == 1 else "rules"
            rows.append(("Hardening", r.benchmark_id, r.backend,
                         f"{r.rules_changed} {unit} changed", f"{r.latency_ms:.3f}"))
        for r in report.oracle:
            label = "Certified kernel" if validate_oracle_metric(r) else "Unconfirmed"
            rows.append(("Oracle", r.benchmark_id, r.backend, f"{label} ({r.outcome})",
                         f"{r.latency_ms:.3f}"))
        yield _Table(
            3, "Verification, Hardening & Oracle Summary", "tab:eval-results", "llllr",
            ("Stage", "Benchmark", "Backend", "Result", "Time (ms)"), rows,
        )


def _markdown_cell(text: str) -> str:
    return (" ".join(text.splitlines()).replace("\\", "\\\\").replace("|", r"\|")
            .replace("<", "&lt;").replace(">", "&gt;").replace("*", r"\*"))


def _markdown_row(row: tuple[str, ...]) -> str:
    return "| " + " | ".join(map(_markdown_cell, row)) + " |"


def render_markdown(report: EvaluationReport) -> str:
    lines = []
    for table in _tables(report):
        lines.extend([
            f"### Table {table.number}. {table.caption}", "",
            _markdown_row(table.headers),
            _markdown_row(tuple({"l": "---", "r": "---:", "c": ":---:"}[c] for c in table.columns)),
        ])
        lines.extend(map(_markdown_row, table.rows))
        lines.append("")
    return "\n".join(lines)


_LATEX_ESCAPES = str.maketrans({
    **{ch: "\\" + ch for ch in "_%&#{}$"},
    "\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
    "|": r"\textbar{}", "<": r"\textless{}", ">": r"\textgreater{}", "–": "--",
})


def escape_latex(text: str) -> str:
    """Escape plain text in one pass so inserted commands are never re-escaped."""
    return " ".join(text.splitlines()).translate(_LATEX_ESCAPES)


# Only fixed headings contain typesetting commands. All supplied cells are text.
_TEX_HEADINGS = {
    "m(P) range": r"\shortstack{\(m(P)\)\\range}",
    "D_sel(P) range": r"\shortstack{\(D\sb{\mathrm{sel}}(P)\)\\range}",
    "|im(R)| range": r"\shortstack{\(|\mathrm{im}(R)|\)\\range}",
    "Median analysis (ms)": r"\shortstack{Median\\analysis (ms)}",
    "Round-trip verified": r"\shortstack{Round-trip\\verified}",
}


def render_latex(report: EvaluationReport) -> str:
    """Produce table floats for inclusion in a document loading booktabs."""
    lines = []
    for table in _tables(report):
        headings = [_TEX_HEADINGS.get(name, escape_latex(name)) for name in table.headers]
        lines.extend([
            r"\begin{table}[tbp]", r"\centering",
            r"\caption{" + escape_latex(table.caption) + "}",
            r"\label{" + table.label + "}",
            r"\footnotesize", r"\setlength{\tabcolsep}{3pt}",
            r"\begin{tabular}{@{}" + table.columns + "@{}}",
            r"\toprule", " & ".join(headings) + r" \\", r"\midrule",
        ])
        for row in table.rows:
            lines.append(" & ".join(map(escape_latex, row)) + r" \\")
        lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}", ""])
    return "\n".join(lines)
