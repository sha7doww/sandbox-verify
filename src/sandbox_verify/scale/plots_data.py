"""Lossless measurements and deterministic paper exports. No solver imports."""

from __future__ import annotations

import csv
import json
from dataclasses import asdict, dataclass, fields
from pathlib import Path


class _Record:
    def to_dict(self) -> dict:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict):
        return cls(**data)


@dataclass(frozen=True)
class S1Row(_Record):
    backend: str
    profile: str
    k: int
    status: str
    solve_ms: float
    plain_status: str
    plain_ms: float
    speedup: float
    decisions: int | None
    conflicts: int | None
    propagations: int | None
    plain_decisions: int | None
    plain_conflicts: int | None
    plain_propagations: int | None
    default_trials: list[dict]
    plain_trials: list[dict]


@dataclass(frozen=True)
class S2Row(_Record):
    backend: str
    rules: int
    k: int
    status: str
    bmc_ms: float
    solve_ms: float
    harden_ms: float
    dfa_ms: float
    residual_count: int
    d_sel: int


@dataclass(frozen=True)
class S3Row(_Record):
    backend: str
    profile: str
    k: int
    depth: int
    contracted_depth: int
    d_sel: int
    nodes: int
    contracted_nodes: int
    node_reduction: float
    status: str
    contracted_status: str
    solve_ms: float
    contracted_ms: float
    speedup: float
    full_trials: list[float]
    contracted_trials: list[float]


@dataclass(frozen=True)
class S4Sample(_Record):
    property: str
    backend: str
    profile: str
    k: int
    status: str
    solve_ms: float
    comparison_backend: str = ""
    comparison_profile: str = ""


@dataclass(frozen=True)
class S4SummaryRow(_Record):
    property: str
    backend: str
    n: int
    min_ms: float
    p50_ms: float
    p90_ms: float
    max_ms: float


@dataclass(frozen=True)
class ScaleReport(_Record):
    python_version: str
    z3_version: str
    quick: bool
    s1: list[S1Row]
    s2: list[S2Row]
    s3: list[S3Row]
    s4: list[S4SummaryRow]
    s4_samples: list[S4Sample]

    @classmethod
    def from_dict(cls, data: dict) -> ScaleReport:
        tables = {"s1": S1Row, "s2": S2Row, "s3": S3Row, "s4": S4SummaryRow,
                  "s4_samples": S4Sample}
        return cls(**{k: [tables[k].from_dict(r) for r in v] if k in tables else v
                      for k, v in data.items()})

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, indent=2, allow_nan=False) + "\n"

    @classmethod
    def from_json(cls, payload: str) -> ScaleReport:
        return cls.from_dict(json.loads(payload))


@dataclass(frozen=True)
class _Table:
    stem: str
    title: str
    note: str
    columns: tuple[str, ...]
    align: str
    rows: list[_Record]


def _tables(report: ScaleReport) -> tuple[_Table, ...]:
    timing = "one check" if report.quick else "the median of three checks"
    return (
        _Table(
            "scale-s1-k", "S1. P1 latency by trace bound",
            f"Each solver time (ms) reports {timing} on identical assertions. "
            "Speedup is plain time divided by default time. Counters for decisions, "
            "conflicts and propagations refer to the default solver. Dashes mark missing counts.",
            ("backend", "profile", "k", "status", "solve_ms", "plain_ms", "speedup",
             "decisions", "conflicts", "propagations"), "llrlrrrrrr", report.s1,
        ),
        _Table(
            "scale-s2-rules", "S2. Policy size and verification cost",
            "The number of live files grows with the number of raw grants. BMC time "
            "includes encoding and solving P1 at k = 1. All times are in ms.",
            ("backend", "rules", "status", "bmc_ms", "solve_ms", "harden_ms",
             "dfa_ms", "residual_count", "d_sel"), "lrlrrrrrr", report.s2,
        ),
        _Table(
            "scale-s3-contraction", "S3. L3 contraction of recursive paths",
            "Both worlds yield the same SBPL P1 verdict at k = 1. Depth counts path components "
            f"and node counts include the root. Each time (ms) reports {timing}. "
            "Speedup is full time divided by contracted time.",
            ("profile", "status", "depth", "contracted_depth", "d_sel", "nodes",
             "contracted_nodes", "node_reduction", "solve_ms", "contracted_ms", "speedup"),
            "llrrrrrrrrr", report.s3,
        ),
        _Table(
            "scale-s4-summary", "S4. Property check latency",
            "Verifier times in ms include witness preferences. P2 counts each direction "
            "once under its source backend. Percentiles use linear interpolation. "
            "Rows marked all pool queries across properties or backends.",
            ("property", "backend", "n", "min_ms", "p50_ms", "p90_ms", "max_ms"),
            "llrrrrr", report.s4,
        ),
    )


_HEADERS = {
    "backend": "Backend", "profile": "Profile", "k": "k", "status": "Verdict",
    "solve_ms": "Solve", "plain_ms": "Plain", "speedup": "Speedup",
    "decisions": "Dec.", "conflicts": "Conf.", "propagations": "Prop.",
    "rules": "R", "bmc_ms": "BMC", "harden_ms": "Harden", "dfa_ms": "DFA",
    "residual_count": "&#124;im(R)&#124;", "d_sel": "D<sub>sel</sub>(P)",
    "depth": "d", "contracted_depth": "d′", "nodes": "N", "contracted_nodes": "N′",
    "node_reduction": "Saved (%)", "contracted_ms": "L3", "property": "Property",
    "n": "n", "min_ms": "Min", "p50_ms": "p50", "p90_ms": "p90", "max_ms": "Max",
}
_TEX_MATH = {
    "k": "k", "rules": "R", "residual_count": r"|\mathrm{im}(R)|",
    "d_sel": r"D_{\mathrm{sel}}(P)", "depth": "d", "contracted_depth": "d'",
    "nodes": "N", "contracted_nodes": "N'", "n": "n", "p50_ms": "p_{50}", "p90_ms": "p_{90}",
}


def _heading(table: _Table, key: str) -> str:
    if key == "solve_ms":
        if "plain_ms" in table.columns:
            return "Default"
        if "contracted_ms" in table.columns:
            return "Full"
    return _HEADERS[key]


def _cell(row: _Record, key: str) -> str:
    value = getattr(row, key)
    if value is None:
        return "--"
    if key == "node_reduction":
        return f"{100 * value:.2f}"
    if isinstance(value, float):
        return f"{value:.3f}"
    if key == "backend":
        return {"sbpl": "SBPL", "landlock": "Landlock"}.get(value, value)
    return str(value)


def _gfm(text: str) -> str:
    return text.replace("\\", "\\\\").replace("|", "&#124;").replace("\n", " ")


def render_markdown(report: ScaleReport) -> str:
    mode = "quick" if report.quick else "full"
    lines = ["# RQ4 scalability", "",
             f"Python {_gfm(report.python_version)}, Z3 {_gfm(report.z3_version)}, {mode} run.",
             "", "All results concern bounded synthetic models. S1 compares the default "
             "simplify, propagate-values and SMT pipeline with the plain solver.", ""]

    def line(cells):
        return "| " + " | ".join(cells) + " |"

    for table in _tables(report):
        lines.extend([f"## {table.title}", "", table.note, "",
                      line(_heading(table, c) for c in table.columns),
                      line("---:" if a == "r" else "---" for a in table.align)])
        for row in table.rows:
            lines.append(line(_gfm(_cell(row, key)) for key in table.columns))
        lines.append("")
    return "\n".join(lines)


_TEX_ESCAPES = str.maketrans({
    **{c: "\\" + c for c in "&%$#_{}"},
    "\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
    "|": r"\textbar{}", "\n": " ",
})


def render_latex(report: ScaleReport) -> str:
    def header(table, key):
        if key in _TEX_MATH:
            return "$" + _TEX_MATH[key] + "$"
        return _heading(table, key).translate(_TEX_ESCAPES)

    mode = "quick" if report.quick else "full"
    env = f"Python {report.python_version}, Z3 {report.z3_version}, {mode} synthetic run."
    lines = ["% Requires booktabs.", "% " + env.replace("\n", " "), ""]
    for table in _tables(report):
        caption = (table.title + ". " + table.note).translate(_TEX_ESCAPES)
        lines.extend([
            r"\begin{table}[tbp]", r"\centering", r"\caption{" + caption + "}",
            r"\label{tab:" + table.stem + "}", r"\footnotesize", r"\setlength{\tabcolsep}{3pt}",
            r"\begin{tabular}{@{}" + table.align + "@{}}", r"\toprule",
            " & ".join(header(table, key) for key in table.columns) + r" \\", r"\midrule",
        ])
        for row in table.rows:
            cells = (_cell(row, key).translate(_TEX_ESCAPES) for key in table.columns)
            lines.append(" & ".join(cells) + r" \\")
        lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}", ""])
    return "\n".join(lines)


def write_artifacts(report: ScaleReport, out_dir: str | Path) -> None:
    """CSV retains unrounded scalar data. JSON additionally preserves the individual trials."""
    root = Path(out_dir)
    root.mkdir(parents=True, exist_ok=True)
    for filename, content in (("scale-report.json", report.to_json()),
                              ("scale-tables.md", render_markdown(report)),
                              ("scale-tables.tex", render_latex(report))):
        (root / filename).write_bytes(content.encode("utf-8"))
    for table in _tables(report):
        names = [f.name for f in fields(table.rows[0]) if not f.name.endswith("_trials")]
        with (root / (table.stem + ".csv")).open("w", encoding="utf-8", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(names)
            writer.writerows([getattr(row, name) for name in names] for row in table.rows)
