"""Generate anonymous synthetic measurements and optional Linux oracle inputs."""

from __future__ import annotations

import argparse
import csv
import io
import json
from pathlib import Path

from ..artifact.exporter import HygieneScanner
from .linux_bundle import BUNDLE_NAME, build_linux_stage2_bundle
from .runner import run_corpus


def _csv(rows):
    records = list(rows)
    fields = dict.fromkeys(k for row in records for k in row)
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(fields), lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    return buf.getvalue()


def _workspace_rows(report):
    for row in report["workspaces"]:
        record = {k: v for k, v in row.items() if k not in ("checks", "hardening")}
        record.update(row["hardening"])
        for check in row["checks"]:
            prefix = f"k{check['k']}_"
            record[prefix + "verdict"] = check["verdict"]
            record[prefix + "ms"] = check["ms"]
        yield record


def _eligibility_rows(report):
    for row in report["policies"]:
        yield {
            **{k: v for k, v in row.items() if k not in ("checks", "disqualifying_reasons")},
            **{c["code"]: c["satisfied"] for c in row["checks"]},
            "reasons": " | ".join(row["disqualifying_reasons"]),
        }


def _tables(report):
    summary = report["eligibility"]
    rates = summary["pass_rates"]

    def percent(value):
        return "n/a" if value is None else f"{100 * value:.2f}"

    yield ("Conditional T2 eligibility in the synthetic corpus (percent)",
           ["Policies", "Eligible", "Rate", *rates],
           [[summary["total"], summary["eligible"], f"{summary['eligible_percent']:.2f}",
             *(percent(rate) for rate in rates.values())]])
    yield ("Selector metrics and eligible depth bounds",
           ["Quantity", "Min", "p50", "p90", "p95", "Max"],
           [[label, *(summary[key][p] for p in ("min", "p50", "p90", "p95", "max"))]
            for label, key in
            (("Selector depth", "d_sel"), ("Residual states", "residual_states"),
             ("Depth bound", "depth_bound"))])
    data = report["by_backend"]
    rows = []
    for key, values in data.items():
        h = values["hardening"]
        rows.append([key, h["plans"], h["rejected"], *(percent(h[name]) for name in (
            "idempotence_rate", "rule_overhead_ratio", "false_block_rate", "protected_block_rate"
        ))])
    yield ("Hardening rates and rule growth (percent), excluding rejected plans from usability",
           ["Backend", "Plans", "Rejected", "Idempotent", "Growth", "Lost", "Blocked"], rows)

    def timing(label, stats):
        fields = ("p50", "p90", "p95", "p99", "max")
        return [label, stats["queries"], *(f"{stats['latency_ms'][key]:.3f}" for key in fields),
                f"{stats['queries_per_worker_second']:.1f}"]

    columns = ["Checks", "p50", "p90", "p95", "p99", "Max", "Checks/s"]
    yield ("Fixed-tree P3 warm query time (ms) and throughput per worker",
           ["Backend", *columns], [timing(k, v["bmc"]) for k, v in data.items()])
    yield ("Rule scaling across backends at bounds 1 to 5 (ms), with separate median setup",
           ["Rules", "Setup", *columns],
           [[n, f"{stats['prepare_ms']['p50']:.3f}", *timing(n, stats)[1:]]
            for n, stats in report["by_rules"].items()])


def _render(report):
    md = ["# Synthetic workspace measurements", "", report["scope"], ""]
    tex = ["% Requires booktabs", "% " + report["scope"], ""]
    for title, cols, rows in _tables(report):
        md.extend(["## " + title, ""])
        tex.extend([r"\begin{table}", r"\centering", r"\small", r"\setlength{\tabcolsep}{3pt}",
                    r"\caption{" + title + "}",
                    r"\begin{tabular}{l" + "r" * (len(cols) - 1) + "}", r"\toprule"])
        for i, row in enumerate([cols, *rows]):
            values = list(map(str, row))
            md.append("| " + " | ".join(values) + " |")
            tex.append(" & ".join(values) + r" \\")
            if i == 0:
                md.append("| " + " | ".join(["---"] * len(cols)) + " |")
                tex.append(r"\midrule")
        md.append("")
        tex.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}", ""])
    return "\n".join(md), "\n".join(tex)


def export_report(report: dict, out_dir: Path, *, emit_linux_bundle: bool = False):
    """Validate each payload before writing. No snapshots or raw host paths."""
    md, tex = _render(report)
    files = {
        "corpus-report.json": json.dumps(report, indent=2, sort_keys=True) + "\n",
        "corpus-workspaces.csv": _csv(_workspace_rows(report)),
        "corpus-stress-rules.csv": _csv(
            {**{key: value for key, value in row.items() if key != "checks"}, **check}
            for row in report["stress"] for check in row["checks"]),
        "corpus-eligibility.csv": _csv(_eligibility_rows(report)),
        "corpus-tables.md": md,
        "corpus-tables.tex": tex,
    }
    if emit_linux_bundle:
        cases = [case.to_dict() for case in build_linux_stage2_bundle()]
        files[BUNDLE_NAME] = json.dumps(cases, indent=2, sort_keys=True) + "\n"
    scanner = HygieneScanner()
    for name, content in files.items():
        if scanner.scan_file(name, content.encode("utf-8")):
            raise ValueError("artifact failed hygiene scan")
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, content in files.items():
        (out_dir / name).write_text(content, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="12 workspaces, up to 50 rules (default)")
    mode.add_argument("--full", action="store_true", help="200 workspaces, up to 500 rules")
    parser.add_argument("--workspaces", type=int)
    parser.add_argument("--max-rules", type=int)
    parser.add_argument("--max-k", type=int, default=4)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--seed", type=int, default=2027)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--emit-linux-bundle", action="store_true")
    args = parser.parse_args(argv)
    limits = (args.workspaces, args.max_rules, args.max_k, args.workers)
    if any(n is not None and n < 1 for n in limits):
        parser.error("workspace count, rule limit, bound and workers must be positive")
    report = run_corpus(workspaces=args.workspaces, max_rules=args.max_rules, workers=args.workers,
                        seed=args.seed, max_k=args.max_k, full=args.full)
    export_report(report, args.out_dir, emit_linux_bundle=args.emit_linux_bundle)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
