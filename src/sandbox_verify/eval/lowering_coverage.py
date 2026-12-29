"""Finite AST-to-IR probe coverage. No policy is installed or executed.

Suite A times one call to lower_unified_validated per input. Suite B checks
independently specified syntax expectations and deliberately faulty translations.
Only Suite A contributes to the corpus totals and timing macros.
"""

from __future__ import annotations

import csv
import io
import json
from collections import Counter
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from statistics import median, quantiles
from tempfile import TemporaryDirectory
from time import perf_counter_ns
from typing import Any, Iterator

from ..artifact.exporter import HygieneScanner
from ..corpus.generator import BACKENDS, Workspace, generate_workspaces as generate_corpus
from ..extractors.ast_types import (
    AccessFs, ExtractedLandlockProfile, LandlockRule, LandlockSkippedPath,
    ParsedBwrapProfile, ParsedSBPLProfile,
)
from ..extractors.bwrap_parser import parse_bwrap_argv
from ..extractors.sbpl_parser import parse_sbpl
from ..harden import HardeningResult, harden_bwrap, harden_landlock, harden_sbpl
from ..ir.lowering import (
    LoweringResult, Status, lower_unified_validated, validate_bwrap_lowering,
    validate_landlock_lowering, validate_sbpl_lowering,
)

_AST = ParsedSBPLProfile | ParsedBwrapProfile | ExtractedLandlockProfile
_VARIANTS = ("raw", "hardened")


@dataclass(frozen=True)
class LoweringBackendSummary:
    backend: str
    variant: str
    profiles_checked: int
    complete_count: int
    partial_unknown_count: int
    rejected_count: int
    total_probes_evaluated: int
    total_probe_mismatches: int
    unsupported_construct_counts_by_kind: dict[str, int]
    hardening_rejections: int
    latency_ns: tuple[int, ...]

    def __post_init__(self) -> None:
        statuses = (self.complete_count, self.partial_unknown_count, self.rejected_count)
        if (sum(statuses) != self.profiles_checked or min(statuses) < 0
                or self.profiles_checked != len(self.latency_ns)
                or not self.latency_ns or min(self.latency_ns) < 0
                or not 0 <= self.hardening_rejections <= self.profiles_checked
                or not 0 <= self.total_probe_mismatches <= self.total_probes_evaluated
                or self.total_probes_evaluated < self.complete_count):
            raise ValueError("Invalid profile or latency counts")

    @property
    def latency_ms(self) -> dict[str, float]:
        samples = self.latency_ns
        # Inclusive linear interpolation uses the observed extrema as endpoints.
        cuts = (quantiles(samples, n=100, method="inclusive") if len(samples) > 1
                else [samples[0]] * 99)
        return {"p50": median(samples) / 1e6, "p90": cuts[89] / 1e6,
                "p95": cuts[94] / 1e6, "max": max(samples) / 1e6}

    def to_dict(self) -> dict[str, Any]:
        return {**asdict(self), "latency_ns": list(self.latency_ns), "latency_ms": self.latency_ms}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LoweringBackendSummary:
        fields = dict(data)
        fields.pop("latency_ms")
        fields["latency_ns"] = tuple(fields["latency_ns"])
        return cls(**fields)


@dataclass(frozen=True)
class FeatureBoundaryRow:
    backend: str
    feature: str
    expected_status: Status
    status: Status
    expected_unsupported_counts_by_kind: dict[str, int]
    unsupported_construct_counts_by_kind: dict[str, int]
    probe_count: int
    mismatch_count: int
    equivalent: bool | None

    @property
    def silent_drops(self) -> int:
        """Count missing expected diagnostics by kind, including repeated operands."""
        missing = (Counter(self.expected_unsupported_counts_by_kind)
                   - Counter(self.unsupported_construct_counts_by_kind))
        return sum(missing.values())

    @property
    def passed(self) -> bool:
        diagnostics = self.unsupported_construct_counts_by_kind
        if (self.expected_status != self.status or self.mismatch_count
                or self.expected_unsupported_counts_by_kind != diagnostics):
            return False
        if self.expected_status == "COMPLETE":
            return self.probe_count > 0 and self.equivalent is True
        return self.probe_count == 0 and self.equivalent is None

    def to_dict(self) -> dict[str, Any]:
        return {**asdict(self), "silent_drops": self.silent_drops, "passed": self.passed}

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FeatureBoundaryRow:
        return cls(**{k: v for k, v in data.items() if k not in ("silent_drops", "passed")})


@dataclass(frozen=True)
class MutationControl:
    backend: str
    mutation: str
    probe_count: int
    mismatch_count: int
    equivalent: bool

    @property
    def detected(self) -> bool:
        return self.equivalent is False and 0 < self.mismatch_count <= self.probe_count


@dataclass(frozen=True)
class LoweringCoverageReport:
    workspaces: int
    seed: int
    backend_summaries: tuple[LoweringBackendSummary, ...]
    feature_rows: tuple[FeatureBoundaryRow, ...]
    mutation_controls: tuple[MutationControl, ...]

    def __post_init__(self) -> None:
        pairs = [(s.backend, s.variant) for s in self.backend_summaries]
        if (pairs != [(b, v) for b in BACKENDS for v in _VARIANTS]
                or any(s.profiles_checked != self.workspaces for s in self.backend_summaries)):
            raise ValueError("Expected raw and hardened profiles for every workspace and backend")
        if (len({(f.backend, f.feature) for f in self.feature_rows}) != len(self.feature_rows)
                or len(self.feature_rows) < 24
                or {f.backend for f in self.feature_rows} != set(BACKENDS)
                or {m.backend for m in self.mutation_controls} != set(BACKENDS)):
            raise ValueError("Incomplete boundary suite")

    @property
    def corpus_totals(self) -> dict[str, int]:
        return {key: sum(getattr(row, key) for row in self.backend_summaries)
                for key in ("profiles_checked", "complete_count", "partial_unknown_count",
                            "rejected_count", "total_probes_evaluated", "total_probe_mismatches",
                            "hardening_rejections")}

    @property
    def median_ms(self) -> float:
        return median(t for s in self.backend_summaries for t in s.latency_ns) / 1e6

    @property
    def silent_drops(self) -> int:
        return sum(row.silent_drops for row in self.feature_rows)

    @property
    def mutations_detected(self) -> int:
        return sum(m.detected for m in self.mutation_controls)

    @property
    def mutation_sensitivity(self) -> float:
        return self.mutations_detected / len(self.mutation_controls)

    @property
    def passed(self) -> bool:
        return (self.corpus_totals["total_probe_mismatches"] == 0
                and all(row.passed for row in self.feature_rows)
                and all(m.detected for m in self.mutation_controls))

    def to_dict(self) -> dict[str, Any]:
        return {
            "workspaces": self.workspaces, "seed": self.seed,
            "backend_summaries": [s.to_dict() for s in self.backend_summaries],
            "corpus_totals": self.corpus_totals, "median_ms": self.median_ms,
            "feature_rows": [row.to_dict() for row in self.feature_rows],
            "silent_drops": self.silent_drops,
            "mutation_controls": [asdict(m) for m in self.mutation_controls],
            "mutations_detected": self.mutations_detected,
            "mutation_sensitivity": self.mutation_sensitivity, "passed": self.passed,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LoweringCoverageReport:
        report = cls(
            data["workspaces"], data["seed"],
            tuple(LoweringBackendSummary.from_dict(s) for s in data["backend_summaries"]),
            tuple(FeatureBoundaryRow.from_dict(f) for f in data["feature_rows"]),
            tuple(MutationControl(**m) for m in data["mutation_controls"]),
        )
        if report.to_dict() != data:
            raise ValueError("Inconsistent coverage report")
        return report


def _prepare_landlock(workspace: Workspace) -> HardeningResult:
    """Materialize only the path metadata needed by the Landlock hardener.

    All present protected objects and writable roots have identity grants in
    the generator. Missing targets stay absent. No host name enters validation.
    """
    source = workspace.extracted_landlock
    with TemporaryDirectory() as directory:
        root = Path(directory).resolve()

        def local(path: str) -> str:
            return str(root / path.lstrip("/"))

        staged = []
        for rule in source.rules:
            name = local(rule.resolved_path)
            path = Path(name)
            if rule.target_kind == "directory":
                path.mkdir(parents=True, exist_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            staged.append(replace(rule, configured_path=name, resolved_path=name))
        result = harden_landlock(
            replace(source, rules=staged),
            protected_paths=[local(p) for p in workspace.policy.protected_canonical_paths],
        )
        normalized = result.hardened_profile
        restored = []
        for rule in normalized.rules:
            name = "/" + Path(rule.resolved_path).relative_to(root).as_posix()
            restored.append(replace(rule, configured_path=name, resolved_path=name))
        return replace(result, hardened_profile=replace(normalized, rules=restored))


def _inputs(workspace: Workspace) -> Iterator[tuple[str, _AST, HardeningResult]]:
    targets = workspace.policy.protected_canonical_paths
    missing = [p for p in targets if workspace.policy.is_nonexistent_target(p)]
    yield "sbpl", workspace.parsed_sbpl, harden_sbpl(workspace.parsed_sbpl, targets)
    # Existing destinations are already enumerated by the corpus. Passing them
    # as masks avoids looking up virtual mount paths on the host.
    yield "bwrap", workspace.parsed_bwrap, harden_bwrap(
        workspace.parsed_bwrap, mask_paths=[p for p in targets if p not in missing],
        missing_deny_paths=missing,
    )
    yield "landlock", workspace.extracted_landlock, _prepare_landlock(workspace)


@dataclass
class _Measurements:
    statuses: Counter[str] = field(default_factory=Counter)
    unsupported: Counter[str] = field(default_factory=Counter)
    probes: int = 0
    mismatches: int = 0
    hardening_rejections: int = 0
    times: list[int] = field(default_factory=list)

    def measure(self, profile: _AST, rejected: bool) -> None:
        start = perf_counter_ns()
        result = lower_unified_validated(profile)
        self.times.append(perf_counter_ns() - start)
        self.statuses[result.status] += 1
        self.unsupported.update(u.kind for u in result.unsupported_constructs)
        self.hardening_rejections += rejected
        if result.validation is not None:
            self.probes += result.validation.probe_count
            self.mismatches += len(result.validation.mismatches)

    def summary(self, backend: str, variant: str) -> LoweringBackendSummary:
        return LoweringBackendSummary(
            backend, variant, len(self.times), self.statuses["COMPLETE"],
            self.statuses["PARTIAL_UNKNOWN"], self.statuses["REJECTED"],
            self.probes, self.mismatches, dict(sorted(self.unsupported.items())),
            self.hardening_rejections, tuple(self.times),
        )


def evaluate_corpus(workspaces: int = 24, seed: int = 2027) -> tuple[LoweringBackendSummary, ...]:
    if workspaces < 1:
        raise ValueError("Expected a positive workspace count")
    measurements = {(b, v): _Measurements() for b in BACKENDS for v in _VARIANTS}
    for workspace in generate_corpus(count=workspaces, seed=seed):
        for backend, raw, plan in _inputs(workspace):
            measurements[backend, "raw"].measure(raw, False)
            # Even a refused plan has an inspectable AST. Count preparation
            # refusals separately from the translator's own decision.
            measurements[backend, "hardened"].measure(plan.hardened_profile, plan.rejected)
    return tuple(group.summary(*key) for key, group in measurements.items())


@dataclass(frozen=True)
class _Fixture:
    feature: str
    profile: _AST
    expected: Status = "COMPLETE"
    kinds: tuple[str, ...] = ()
    options: dict[str, Any] = field(default_factory=dict)


def _sbpl_fixtures() -> Iterator[_Fixture]:
    def parse(form: str, **params: str) -> ParsedSBPLProfile:
        return parse_sbpl("(version 1) (deny default) " + form, params=params)

    yield _Fixture("Literal", parse('(allow file-read* (literal "/src/index"))'))
    yield _Fixture("Subpath", parse('(allow file-write* (subpath "/out"))'))
    for label, form in (
        ("Single escape", r'(allow file-read* (regex #"^/src/main\.c$"))'),
        ("Double escape", r'(allow file-read* (regex #"^/src/main\\.c$"))'),
    ):
        yield _Fixture(label, parse(form), options={
            "probe_paths": ("/src/main.c", "/src/mainXc", r"/src/main\.c", r"/src/main\Xc"),
        })
    yield _Fixture("Vnode type", parse('(allow file-read* (vnode-type DIRECTORY))'))
    yield _Fixture("All, any, not", parse(
        '(allow file-read* (require-all (require-any (subpath "/src") (literal "/index"))'
        ' (require-not (subpath "/src/generated"))))'
    ))
    yield _Fixture("Commands 80, 110", parse('(deny system-fcntl (fcntl-command 80 110))'))
    binding = '(allow file-write* (subpath (param "OUT")))'
    yield _Fixture("Bound param", parse(binding, OUT="/out"))
    for label, form, kinds in (
        ("Unbound param", binding, ("param",)),
        ("Two unbound params", '(allow file-read* (literal (param "A") (param "B")))',
         ("param", "param")),
        ("Conditional", "(if (defined? 'OPTION) (allow file-read*))", ("if",)),
        ("FS filter", '(deny file-write* (fsctl-command 1))', ("fsctl-command",)),
        ("Import", '(import "base.sb")', ("import",)),
        ("Signal modifier", "(deny file-write* (with send-signal SIGKILL))", ("send-signal",)),
    ):
        yield _Fixture(label, parse(form), "PARTIAL_UNKNOWN", kinds)


def _bwrap_fixtures() -> Iterator[_Fixture]:
    def parse(*args: str) -> ParsedBwrapProfile:
        return parse_bwrap_argv(["bwrap", *args, "--", "build"])

    yield _Fixture("Read-only and bind", parse("--ro-bind", "/src", "/src", "--bind", "/out", "/out"))
    yield _Fixture("Device bind", parse("--dev-bind", "/dev", "/dev"))
    yield _Fixture("Optional binds", parse(
        "--ro-bind-try", "/lib", "/lib", "--bind-try", "/cache", "/cache",
    ), options={"setup_existing_paths": {"/lib"}})
    yield _Fixture("Tmpfs and remount", parse("--tmpfs", "/tmp", "--remount-ro", "/tmp"))
    yield _Fixture("Directory and link", parse("--dir", "/work", "--symlink", "work", "/current"))
    yield _Fixture("Dev and proc", parse("--dev", "/dev", "--proc", "/proc"))
    for label, args in (
        ("Unknown option", ("--future-flag", "value", "--dir", "/out")),
        ("Bind data", ("--bind-data", "3", "/data")),
        ("Read-only data", ("--ro-bind-data", "4", "/data")),
        ("File", ("--file", "5", "/data")),
        ("Message queue", ("--mqueue", "/dev/mqueue")),
        ("Mode prefix", ("--perms", "0700", "--dir", "/out")),
    ):
        yield _Fixture(label, parse(*args), "PARTIAL_UNKNOWN", (args[0],))


@dataclass
class _Outcome(ExtractedLandlockProfile):
    """Optional producer annotations recognized by the checked lowerer."""

    ruleset_applied: bool = True
    degraded: bool = False
    unavailable: bool = False


def _landlock_fixtures() -> Iterator[_Fixture]:
    def layer(abi: int, *grants: tuple[str, AccessFs], **outcome: Any) -> _Outcome:
        handled = AccessFs.from_all(abi) if 1 <= abi <= 5 else AccessFs.NONE
        return _Outcome(
            abi, "best_effort", handled_access_fs=int(handled),
            handled_access_flags=handled.flag_names(),
            rules=[LandlockRule(path, path, int(mask), mask.flag_names(), "baseline", order=i)
                   for i, (path, mask) in enumerate(grants)],
            **outcome,
        )

    parent = ("/work", AccessFs.READ_FILE | AccessFs.READ_DIR)
    for abi in range(1, 6):
        yield _Fixture(f"ABI {abi}", layer(abi, ("/work", AccessFs.from_all(abi))))
    yield _Fixture("Additive grants", layer(5, parent, ("/work/out", AccessFs.WRITE_FILE)))
    yield _Fixture("REFER", layer(2, ("/work", AccessFs.REFER | AccessFs.READ_DIR),
                                   ("/work/out", AccessFs.WRITE_FILE)))
    yield _Fixture("No layer applied", layer(5, parent, ruleset_applied=False, enforced=False))
    yield _Fixture("Skipped path", layer(5, parent, skipped_paths=[
        LandlockSkippedPath("/cache", "read_write", "not_found"),
    ]))
    for abi in (0, 6):
        yield _Fixture(f"ABI {abi}", layer(abi, ruleset_applied=False, enforced=False),
                       "REJECTED", ("abi",))
    yield _Fixture("Degraded", layer(5, parent, degraded=True), "REJECTED", ("status",))
    yield _Fixture("Unavailable", layer(5, ruleset_applied=False, enforced=False, unavailable=True),
                   "REJECTED", ("status",))


def _controls(case: _Fixture, result: LoweringResult) -> Iterator[MutationControl]:
    """Perturb one decision at a time and recheck against the unchanged AST."""
    profile = result.ir_profile
    if result.status != "COMPLETE":
        return
    if case.feature in ("Literal", "Commands 80, 110"):
        rule = profile.rules[-1]
        flipped = replace(rule, decision="deny" if rule.decision == "allow" else "allow")
        mutant = replace(profile, rules=(*profile.rules[:-1], flipped))
        changes = [("Flip " + case.feature.lower(), mutant)]
        validate = validate_sbpl_lowering
    elif case.feature == "Read-only and bind":
        readonly, writable = profile.mounts
        changes = [
            ("Make source writable",
             replace(profile, mounts=(replace(readonly, kind="bind"), writable))),
            ("Make output read-only",
             replace(profile, mounts=(readonly, replace(writable, kind="ro-bind")))),
        ]
        validate = validate_bwrap_lowering
    elif case.feature in ("Additive grants", "REFER"):
        parent, child = profile.rules
        if case.feature == "REFER":
            parent = replace(parent, access_mask=parent.access_mask & ~int(AccessFs.REFER))
            changes = [("Remove REFER", replace(profile, rules=(parent, child)))]
        else:
            changes = [("Drop child grant", replace(profile, rules=(parent,)))]
        validate = validate_landlock_lowering
    else:
        return
    for name, mutant in changes:
        report = validate(case.profile, mutant, **case.options)
        yield MutationControl(result.backend, name, report.probe_count,
                              len(report.mismatches), report.equivalent)


def evaluate_features() -> tuple[tuple[FeatureBoundaryRow, ...], tuple[MutationControl, ...]]:
    rows, controls = [], []
    for case in (*_sbpl_fixtures(), *_bwrap_fixtures(), *_landlock_fixtures()):
        result = lower_unified_validated(case.profile, **case.options)
        check = result.validation
        rows.append(FeatureBoundaryRow(
            result.backend, case.feature, case.expected, result.status,
            dict(Counter(case.kinds)), dict(Counter(u.kind for u in result.unsupported_constructs)),
            check.probe_count if check else 0, len(check.mismatches) if check else 0,
            check.equivalent if check else None,
        ))
        controls.extend(_controls(case, result))
    return tuple(rows), tuple(controls)


def evaluate_lowering_coverage(workspaces: int = 24, seed: int = 2027) -> LoweringCoverageReport:
    summaries = evaluate_corpus(workspaces, seed)
    rows, controls = evaluate_features()
    return LoweringCoverageReport(workspaces, seed, summaries, rows, controls)


_NAMES = {"sbpl": "SBPL", "bwrap": "bwrap", "landlock": "Landlock"}
_CODES = {"COMPLETE": "C", "PARTIAL_UNKNOWN": "P", "REJECTED": "R"}
_TIMINGS = ("p50", "p90", "p95", "max")


def _diagnostics(counts: dict[str, int]) -> str:
    return ", ".join(f"{key} ({n})" for key, n in sorted(counts.items())) or "-"


def render_csv(report: LoweringCoverageReport) -> str:
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    keys = ("backend", "variant", "profiles_checked", "complete_count", "partial_unknown_count",
            "rejected_count", "total_probes_evaluated", "total_probe_mismatches",
            "hardening_rejections")
    writer.writerow([*keys, "unsupported_construct_counts_by_kind",
                     *(f"latency_{key}_ms" for key in _TIMINGS)])
    for row in report.backend_summaries:
        times = row.latency_ms
        writer.writerow([*(getattr(row, key) for key in keys),
                         json.dumps(row.unsupported_construct_counts_by_kind, sort_keys=True),
                         *(times[key] for key in _TIMINGS)])
    return output.getvalue()


def _corpus_rows(report: LoweringCoverageReport) -> Iterator[tuple]:
    for s in report.backend_summaries:
        yield (_NAMES[s.backend], s.variant, s.profiles_checked, s.complete_count,
               s.partial_unknown_count, s.rejected_count, s.total_probes_evaluated,
               s.total_probe_mismatches, s.hardening_rejections)


def _latency_rows(report: LoweringCoverageReport) -> Iterator[tuple]:
    for s in report.backend_summaries:
        times = s.latency_ms
        yield (_NAMES[s.backend], s.variant, *(f"{times[key]:.3f}" for key in _TIMINGS))


def _control_rows(report: LoweringCoverageReport) -> Iterator[tuple]:
    for m in report.mutation_controls:
        yield (_NAMES[m.backend], m.mutation, m.probe_count, m.mismatch_count,
               "yes" if m.detected else "no")


def _sensitivity(report: LoweringCoverageReport) -> str:
    n = len(report.mutation_controls)
    return f"{report.mutations_detected}/{n} ({report.mutation_sensitivity:.1%})"


def _workspace_count(report: LoweringCoverageReport) -> str:
    return f"{report.workspaces} workspace" + ("" if report.workspaces == 1 else "s")


def render_markdown(report: LoweringCoverageReport) -> str:
    total = report.corpus_totals
    lines = [
        "# Translation validation", "",
        "Probe agreement compares extractor ASTs with static IR on a finite set of requests. "
        "It makes no claim about kernel behavior.", "",
        "## A. Workspace corpus", "",
        f"{_workspace_count(report)}, seed {report.seed}. "
        f"Across {total['profiles_checked']} lowerings, {total['total_probe_mismatches']} of "
        f"{total['total_probes_evaluated']} probes disagreed. "
        "Each raw or hardened profile is checked against its own translation.", "",
        "Refused counts plans rejected during hardening. Their inspectable ASTs are still "
        "lowered. Only attempted probes contribute to the probe counts.", "",
    ]

    def table(headers: tuple, rows: Iterator[tuple]) -> None:
        lines.extend(["| " + " | ".join(headers) + " |", "|" + " --- |" * len(headers)])
        lines.extend("| " + " | ".join(map(str, row)) + " |" for row in rows)
        lines.append("")

    table(("Backend", "Input", "Profiles", "Complete", "Partial unknown", "Rejected",
           "Probes", "Mismatches", "Refused", "Unsupported kinds (count)"),
          ((*row, _diagnostics(s.unsupported_construct_counts_by_kind))
           for row, s in zip(_corpus_rows(report), report.backend_summaries)))
    lines.extend([
        "### Lowering and validation time (ms)", "",
        f"Pooled median {report.median_ms:.3f} ms. One wall-clock sample per call, including "
        "refusals and excluding generation, parsing, hardening and rendering. "
        "Percentiles use linear interpolation over the observed range.", "",
    ])
    table(("Backend", "Input", "p50", "p90", "p95", "Maximum"), _latency_rows(report))
    lines.extend([
        "## B. Grammar and feature boundaries", "",
        f"{sum(f.passed for f in report.feature_rows)}/{len(report.feature_rows)} fixtures "
        f"met their expectations. Silent drops total {report.silent_drops}. "
        "Each missing expected diagnostic counts once, by kind and fixture. "
        "Zero probes means validation was withheld.", "",
    ])
    table(("Backend", "Feature", "Expected", "Observed", "Expected kinds (count)",
           "Observed kinds (count)", "Probes", "Mismatches", "Silent drops"),
          ((_NAMES[f.backend], f.feature, f.expected_status, f.status,
            _diagnostics(f.expected_unsupported_counts_by_kind),
            _diagnostics(f.unsupported_construct_counts_by_kind), f.probe_count, f.mismatch_count,
            f.silent_drops) for f in report.feature_rows))
    lines.extend(["### Negative controls", "",
                  f"Detected {_sensitivity(report)} injected mutations. Control probes and "
                  "mismatches are excluded from both suites' unmodified results.", ""])
    table(("Backend", "Mutation", "Probes", "Mismatches", "Detected"), _control_rows(report))
    return "\n".join(lines)


def _tex(value: Any) -> str:
    escapes = {"\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
               **{s: "\\" + s for s in "&%$#_{}"}}
    text = "".join(escapes.get(ch, ch) for ch in str(value))
    return text.replace("--", "-{}-")


def render_latex(report: LoweringCoverageReport) -> str:
    totals = report.corpus_totals
    macros = {
        "LoweringProfilesTotal": totals["profiles_checked"],
        "LoweringTotalProbes": totals["total_probes_evaluated"],
        "LoweringProbeMismatches": totals["total_probe_mismatches"],
        "LoweringSilentDrops": report.silent_drops,
        "LoweringCompleteCount": totals["complete_count"],
        "LoweringPartialUnknownCount": totals["partial_unknown_count"],
        "LoweringRejectedCount": totals["rejected_count"],
        "LoweringMedianMs": f"{report.median_ms:.3f}",
    }
    lines = ["% Requires booktabs. Corpus totals exclude fixtures and negative controls.",
             *(rf"\newcommand{{\{key}}}{{{value}}}" for key, value in macros.items()), ""]

    def table(label: str, caption: str, spec: str, headers: tuple, rows: Iterator[tuple]) -> None:
        def line(cells: tuple) -> str:
            return " & ".join(map(_tex, cells)) + r" \\"

        lines.extend([
            r"\begin{table}[tbp]", r"\centering", r"\caption{" + _tex(caption) + "}",
            rf"\label{{tab:lowering-{label}}}", r"\footnotesize\setlength{\tabcolsep}{3pt}",
            r"\begin{tabular}{@{}" + spec + r"@{}}", r"\toprule", line(headers), r"\midrule",
        ])
        previous = None
        for row in rows:
            if previous and previous != row[0]:
                lines.append(r"\addlinespace[2pt]")
            lines.append(line(row if previous != row[0] else ("", *row[1:])))
            previous = row[0]
        lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}", ""])

    table("corpus",
          f"AST-to-IR translation across {_workspace_count(report)} (seed {report.seed}). "
          "C, P and R count complete, partially unknown and rejected translations. "
          "Diff. counts disagreements on finite probes. Refused counts hardener refusals "
          "whose ASTs were still translated.",
          "llrrrrrrr", ("Backend", "Input", "N", "C", "P", "R", "Probes", "Diff.", "Refused"),
          _corpus_rows(report))
    table("latency",
          "Lowering and validation latency in milliseconds per corpus input. "
          "Timing includes rejected translations and excludes preparation.",
          "llrrrr", ("Backend", "Input", "p50", "p90", "p95", "Max."), _latency_rows(report))
    table("features",
          "Grammar coverage. Expected and observed outcomes use C (complete), P (partially "
          "unknown) and R (rejected). Kind gives the diagnostic and count. Lost counts "
          "missing expected diagnostics. Zero probes indicates withheld validation.",
          "llcclrrr", ("Backend", "Feature", "Exp.", "Obs.", "Kind", "Probes", "Diff.", "Lost"),
          ((_NAMES[f.backend], f.feature, _CODES[f.expected_status], _CODES[f.status],
            _diagnostics(f.unsupported_construct_counts_by_kind), f.probe_count,
            f.mismatch_count, f.silent_drops) for f in report.feature_rows))
    table("controls",
          f"Detection of injected IR errors. The validators detected {_sensitivity(report)} "
          "mutations. These probes are excluded from corpus totals.",
          "llrrc", ("Backend", "Mutation", "Probes", "Diff.", "Detected"), _control_rows(report))
    return "\n".join(lines)


def write_artifacts(report: LoweringCoverageReport, out_dir: Path) -> None:
    """Check the exact UTF-8 payloads before writing any of them."""
    artifacts = {
        "lowering-coverage-report.json": json.dumps(
            report.to_dict(), indent=2, sort_keys=True, allow_nan=False,
        ) + "\n",
        "lowering-coverage.csv": render_csv(report),
        "lowering-coverage-tables.md": render_markdown(report),
        "lowering-coverage-tables.tex": render_latex(report),
    }
    scanner = HygieneScanner()
    payloads = {name: text.encode("utf-8") for name, text in artifacts.items()}
    findings = [issue for name, data in payloads.items() for issue in scanner.scan_file(name, data)]
    if findings:
        raise ValueError(f"Artifact hygiene check failed ({len(findings)} findings)")
    if out_dir.is_symlink() or any((out_dir / name).is_symlink() for name in payloads):
        raise ValueError("Refusing to write through a symbolic link")
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, payload in payloads.items():
        (out_dir / name).write_bytes(payload)
