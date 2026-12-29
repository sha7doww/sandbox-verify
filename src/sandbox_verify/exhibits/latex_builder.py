"""Deterministic offline rendering. Only selected measurements enter the paper."""

from __future__ import annotations

import csv
import hashlib
import io
from dataclasses import dataclass, replace
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from typing import Iterable

from sandbox_verify.artifact.exporter import HygieneScanner

from .ledger import UNPINNED, ExhibitBundleData, ExhibitManifest, source_tree_binding


_ESCAPES = str.maketrans({
    **{c: "\\" + c for c in "&%$#_{}"},
    "\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
    "|": r"\textbar{}", "\n": " ", "\r": " ",
})
_HEADINGS = {"Dsel(P)": r"$D_{\mathrm{sel}}(P)$", "k": "$k$", "R": "$R$"}
_BACKENDS = {"sbpl": "SBPL", "bwrap": "bwrap", "landlock": "Landlock",
             "unconfined": "Unconfined"}


class HygieneError(ValueError):
    """Withhold the whole bundle when any final byte stream fails review."""


def escape_latex(text: str) -> str:
    return text.translate(_ESCAPES)


def _tex(value: object) -> str:
    return escape_latex(str(value)).replace(" -> ", r" $\to$ ")


def _md(value: object) -> str:
    return str(value).replace("\\", "\\\\").replace("|", "&#124;").replace("\n", " ")


@dataclass(frozen=True)
class _Table:
    label: str
    title: str
    headings: tuple[str, ...]
    align: str
    rows: list[tuple]
    note: str
    sources: tuple[tuple[str, str], ...] = ()

    def latex(self) -> str:
        sizing = (r"\scriptsize\setlength{\tabcolsep}{2pt}" if len(self.headings) > 9 else
                  r"\footnotesize\setlength{\tabcolsep}{3pt}")
        lines = [
            r"\begin{table}[tbp]", r"\centering", r"\caption{" + _tex(self.title) + "}",
            r"\label{tab:" + self.label + "}", sizing,
            r"\renewcommand{\arraystretch}{1.12}",
            r"\begin{tabular}{@{}" + self.align + "@{}}", r"\toprule",
            " & ".join(_HEADINGS.get(h, _tex(h)) for h in self.headings) + r" \\", r"\midrule",
        ]
        lines.extend(" & ".join(map(_tex, row)) + r" \\" for row in self.rows)
        lines.extend([r"\bottomrule", r"\end{tabular}\par\smallskip",
                      r"\raggedright " + _tex(self.note) + r"\par"])
        for system, digest in self.sources:
            lines.append(_tex(system) + r" SHA-256 \texttt{" + digest + r"}\par")
        return "\n".join([*lines, r"\end{table}", ""])

    def markdown(self) -> str:
        def line(values):
            return "| " + " | ".join(map(_md, values)) + " |"

        lines = ["## " + self.title, "", line(self.headings),
                 line("---:" if a == "r" else "---" for a in self.align),
                 *map(line, self.rows), "", self.note, ""]
        for system, digest in self.sources:
            lines.append(f"- {system} SHA-256 `{digest}`")
        return "\n".join(lines) + "\n"


def _verification(data: ExhibitBundleData) -> _Table:
    rows = [
        (c.finding_id, c.agent, c.backend, c.property_checked, c.d_sel,
         c.raw_status, c.raw_min_k, f"{c.raw_solve_ms:.3f}", c.hardened_status,
         "sat" if c.hardened_non_vacuous_sat else "unproven", c.smt_verify_cross_check_status)
        for c in data.e2e
    ]
    return _Table(
        "e2e-verification", "RQ1 and RQ2. Bounded Z3 verification of compiler outputs",
        ("Case", "Agent", "Backend", "Property", "Dsel(P)", "Raw", "k", "Raw ms",
         "Hardened", "Benign", "SMT"), "llllrlrrlll", rows,
        "The bound k is the first satisfiable bound or the limit checked. Benign reports "
        "the non-vacuity query after hardening. SMT gives the cross-family smt_verify verdict.",
    )


def _live(data: ExhibitBundleData) -> tuple[_Table, _Table]:
    systems = (("macos", "macOS"), ("linux", "Linux"))
    counts = []
    for key, name in (*systems, ("", "Total")):
        group = [c for c in data.oracle if not key or c.source == key]
        kinds = [c.observation_kind for c in group]
        counts.append((name, sum(c.completed for c in group), sum(c.startup_blocked for c in group),
                       f"{len(group) - kinds.count(None)}/{len(group)}",
                       kinds.count("positive_all_ok"), kinds.count("kernel_denial_observed"),
                       kinds.count("omitted_fail_open")))
    provenance = ""
    if data.supplied_linux_release:
        provenance = f" The experiment description specifies Linux {data.supplied_linux_release}."
    totals = _Table(
        "live-oracle", "RQ3. AUD-05 certified live observations",
        ("System", "Completed", "Startup blocks", "Certified", "All OK", "Denial", "Omission"),
        "lrrrrrr", counts,
        "Certified counts are fractions of reported cases. Each receipt binds an ordered live "
        "trace and complete before and after snapshots. Under enforcement, all steps succeeded "
        "(All OK) or at least one step returned a kernel errno (Denial). Omission records a "
        "documented fail-open case with no Landlock ruleset."
        + provenance,
        tuple((name, data.input_sha256[key + "_live"]) for key, name in systems),
    )
    by_ref = {c.ref: c for c in data.oracle}
    pairs = {p.before_ref: p for p in data.pairs}
    after = {p.after_ref for p in data.pairs}
    codes = {"positive_all_ok": "P", "kernel_denial_observed": "D",
             "omitted_fail_open": "O", None: "--"}
    details = []
    for c in data.oracle:
        if c.ref in after:
            continue
        pair = pairs.get(c.ref)
        cases = [c]
        changes = {}
        if pair:
            cases.append(by_ref[pair.after_ref])
            for flip in pair.flips:
                change = f"{flip.before} -> {flip.after}"
                changes.setdefault(change, []).append(str(flip.index))
        else:
            for i, status in enumerate(c.statuses):
                if status != "OK":
                    changes.setdefault(status, []).append(str(i))
        readings = ", ".join(",".join(indices) + " " + change
                             for change, indices in changes.items())
        details.append((
            ", ".join(x.ref for x in cases), _BACKENDS[c.backend],
            ", ".join(f"{x.statuses.count('OK')}/{len(x.statuses)}" if x.completed else "--"
                      for x in cases),
            ", ".join(codes[x.observation_kind] for x in cases),
            readings or "--",
        ))
    note = (
        f"{data.flipped_count}/{len(data.pairs)} before/after pairs changed, with "
        f"{data.step_flip_count} step transitions across completed pairs. "
        "M and L index the macOS and Linux reports from one. Step indices start at zero. "
        "P denotes all OK, D a kernel denial and O a documented omission. "
        "A dash in the AUD-05 column indicates an uncertified trace."
    )
    omitted = [c.ref for c in data.oracle if c.observation_kind == "omitted_fail_open"]
    if omitted:
        note += " The Landlock ruleset was omitted in " + ", ".join(omitted) + "."
    if any("ERR" in c.statuses for c in data.oracle):
        note += " ERR denotes an unspecified error."
    observations = _Table(
        "live-steps", "RQ3. Recorded step outcomes before and after hardening",
        ("Cases", "Backend", "OK/steps", "AUD-05", "Changed steps or single-case errors"),
        "lllll", details, note,
    )
    return totals, observations


def _rate(a: int, b: int) -> str:
    return f"{a}/{b} ({a / b:.1%})" if b else "--"


def _hardening(data: ExhibitBundleData) -> _Table:
    rows = [
        (_BACKENDS[r.backend], r.policies,
         f"{r.overhead.median:.1%}" if r.overhead else "--",
         f"{r.overhead.p95:.1%}" if r.overhead else "--",
         _rate(*r.isolated), _rate(*r.shared_ancestor),
         _rate(r.protected_before, r.protected_total), _rate(r.protected_after, r.protected_total))
        for r in data.hardening
    ]
    return _Table(
        "hardening-usability", "RQ4. Rule overhead and usability on paired synthetic policies",
        ("Backend", "Policies", "Median", "P95", "Isolated", "Shared ancestor",
         "Before", "After"), "lrrrrrrr", rows,
        "Median and P95 give relative rule growth for nonempty policies. Isolated and "
        "shared-ancestor columns count newly blocked benign operations among those previously "
        "allowed. Before and after give protected writes blocked in the static model.",
    )


def _scalability(data: ExhibitBundleData) -> tuple[_Table, ...]:
    return (
        _Table(
            "scale-s1", "RQ4. S1. Z3 tactic speedup by trace bound",
            ("Backend", "Profile", "k", "Status", "Plain ms", "Default ms", "Speedup"),
            "llrlrrr",
            [(_BACKENDS[r.backend], r.profile, r.k, r.status, f"{r.plain_ms:.3f}",
              f"{r.solve_ms:.3f}", f"{r.speedup:.2f}") for r in data.s1],
            "Speedup divides plain by default solver time on the same assertions. "
            f"The median across comparisons is {median(r.speedup for r in data.s1):.2f}.",
        ),
        _Table(
            "scale-s2", "RQ4. S2. Verification time by policy size",
            ("Backend", "R", "k", "Status", "BMC ms", "Solve ms", "Harden ms", "DFA ms"),
            "lrrlrrrr",
            [(_BACKENDS[r.backend], r.rules, r.k, r.status, f"{r.bmc_ms:.3f}",
              f"{r.solve_ms:.3f}", f"{r.harden_ms:.3f}", f"{r.dfa_ms:.3f}") for r in data.s2],
            "The number of live files grows with the rule count R. Bounded model checking "
            "(BMC) time includes both encoding and solving.",
        ),
        _Table(
            "scale-s3", "RQ4. S3. L3 contraction of recursive paths",
            ("Backend", "Profile", "k", "Status", "Depth", "L3 depth", "Full ms", "L3 ms",
             "Speedup"), "llrlrrrrr",
            [(_BACKENDS[r.backend], r.profile, r.k, r.status, r.depth, r.contracted_depth,
              f"{r.solve_ms:.3f}", f"{r.contracted_ms:.3f}", f"{r.speedup:.2f}") for r in data.s3],
            "Depth counts path components. Speedup divides full by contracted solve time. "
            "Each comparison has matching solver verdicts.",
        ),
    )


def _csv(rows: tuple, names: Iterable[str]) -> str:
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    columns = tuple(names)
    writer.writerow(columns)
    writer.writerows([getattr(row, k) for k in columns] for row in rows)
    return stream.getvalue()


def _macros(data: ExhibitBundleData) -> str:
    values = {
        "NumLiveCasesTotal": data.certified_count,
        "NumLiveCasesReported": len(data.oracle),
        "NumLiveCasesCompleted": data.completed_count,
        "NumLiveObsCertified": data.certified_observation_count,
        "NumLivePositiveAllOk": data.certified_positive_count,
        "NumLiveDenialObserved": data.certified_denial_count,
        "NumLiveOmittedFailOpen": data.certified_omitted_fail_open_count,
        "NumLiveStartupBlocked": data.startup_blocked_count,
        "NumLiveBeforeAfterPairs": len(data.pairs),
        "NumLiveBeforeAfterPairsFlipped": data.flipped_count,
        "NumLiveStepFlips": data.step_flip_count,
        "NumEtoECases": len(data.e2e),
        "NumEtoESat": sum(c.raw_status == "sat" for c in data.e2e),
        "NumEtoENegUnsat": sum(c.raw_status == "unsat" for c in data.e2e),
        "NumEtoEHardenedUnsat": sum(c.hardened_status == "unsat" for c in data.e2e),
        "NumEtoEUnsatNonVacuous": sum(c.hardened_status == "unsat" and c.hardened_non_vacuous_sat
                                      for c in data.e2e),
        "NumEtoESmtCertified": sum(c.smt_verify_cross_check_status == "CERTIFIED"
                                   for c in data.e2e),
        "TacticMedianSpeedup": f"{median(r.speedup for r in data.s1):.2f}",
        "ContractionMaxDepth": max(r.depth for r in data.s3),
        "HardeningPoliciesCount": data.hardening[0].policies,
        "HardeningBackendCount": len(data.hardening),
        "HardeningMeasurements": sum(r.policies for r in data.hardening),
        # Content-addressed release identity. Always defined so a paper that
        # cites it still compiles from an unpinned bundle.
        "SourceTreeDigestShort": data.source_tree_short,
        "SourceTreeFileCount": (UNPINNED if data.source_tree_file_count is None
                                else data.source_tree_file_count),
    }
    certified = data.certified_by_platform
    for source, name in (("macos", "MacOS"), ("linux", "Linux")):
        cases = [c for c in data.oracle if c.source == source]
        values["NumLive" + name] = sum(c.certified for c in cases)
        values["NumLive" + name + "Certified"] = certified[source]
        values["NumLive" + name + "Completed"] = sum(c.completed for c in cases)
    for status in ("sat", "unsat"):
        ratios = [r.speedup for r in data.s3 if r.status == status]
        if ratios:
            values[f"ContractionMax{status.title()}Speedup"] = f"{max(ratios):.2f}"
    return (
        "% NumLiveCasesTotal, NumLiveMacOS and NumLiveLinux retain positive-only counts.\n"
        "% NumLiveObsCertified includes denials and documented omissions.\n"
        "% Pair and step counts describe completed observations, including denials.\n"
        "% SourceTreeDigestShort abbreviates the aggregate source digest, or reads "
        f"{UNPINNED}.\n"
        + "".join(r"\newcommand{\%s}{%s}" % (k, v) + "\n" for k, v in values.items())
    )


def render_exhibits(data: ExhibitBundleData) -> tuple[dict[str, bytes], ExhibitManifest]:
    """Check the actual publication bytes, including the manifest, before any write."""
    if data.source_tree_digest is not None:
        # Revalidate a binding that may have been assembled by hand, so a
        # malformed digest cannot reach a macro body or the manifest.
        data = replace(data, source_tree_digest=source_tree_binding(data.source_tree_digest))
    groups = {
        "e2e-verification": (_verification(data),),
        "live-oracle": _live(data),
        "hardening-usability": (_hardening(data),),
        "scalability": _scalability(data),
    }
    payloads = {"paper-macros.tex": _macros(data).encode()}
    for name, tables in groups.items():
        tex = "% Requires booktabs.\n" + "\n".join(t.latex() for t in tables)
        payloads[f"tab-{name}.tex"] = tex.encode()
        payloads[f"tab-{name}.md"] = "\n".join(t.markdown() for t in tables).encode()
    for name, rows, columns in (
        ("s1", data.s1, "backend profile k status plain_status solve_ms plain_ms speedup"),
        ("s2", data.s2, "backend rules k status bmc_ms solve_ms harden_ms dfa_ms"),
        ("s3", data.s3, "backend profile k depth contracted_depth status contracted_status "
                        "solve_ms contracted_ms speedup"),
    ):
        payloads[f"fig-scale-{name}.csv"] = _csv(rows, columns.split()).encode()
    manifest = ExhibitManifest(
        input_sha256=data.input_sha256,
        output_sha256={k: hashlib.sha256(v).hexdigest() for k, v in payloads.items()},
        hygiene_passed=True, expected_live=len(data.oracle), completed_live=data.completed_count,
        certified_live=data.certified_count,
        evidence_bindings={c.ref: c.evidence.binding_sha256 for c in data.oracle if c.certified},
        certified_observation_count=data.certified_observation_count,
        certified_positive_count=data.certified_positive_count,
        certified_denial_count=data.certified_denial_count,
        certified_omitted_fail_open_count=data.certified_omitted_fail_open_count,
        certified_by_platform=data.certified_by_platform,
        observation_bindings={c.ref: c.observation_receipt.binding_sha256 for c in data.oracle
                              if c.observation_receipt is not None},
        exclusions={c.ref: c.exclusion for c in data.oracle if c.exclusion},
        startup_blocked=data.startup_blocked_count, pairs_flipped=data.flipped_count,
        step_transitions=data.step_flip_count,
        supplied_linux_release=data.supplied_linux_release,
        source_tree_sha256=data.source_tree_sha256,
        source_tree_short=data.source_tree_short,
        source_tree_file_count=data.source_tree_file_count,
        environment=data.source_tree_environment,
    )
    payloads["exhibits-manifest.json"] = manifest.to_json().encode()
    scanner = HygieneScanner()
    findings = [f for name, body in payloads.items() for f in scanner.scan_file(name, body)]
    if findings:
        raise HygieneError(f"Exhibit hygiene check failed with {len(findings)} findings.")
    return payloads, manifest


def write_exhibits(data: ExhibitBundleData, out_dir: Path) -> ExhibitManifest:
    payloads, manifest = render_exhibits(data)
    root = Path(out_dir)
    root.mkdir(parents=True, exist_ok=True)
    if root.is_symlink() or any((root / name).is_symlink() for name in payloads):
        raise ValueError("refusing symlinked exhibit destination")
    with TemporaryDirectory(dir=root) as temp:
        for name, body in payloads.items():
            (Path(temp) / name).write_bytes(body)
        for name in payloads:  # Publish the manifest last.
            (Path(temp) / name).replace(root / name)
    return manifest
