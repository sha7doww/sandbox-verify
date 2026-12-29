"""Paired, static hardening measurements on the evaluation corpus.

SBPL keeps the symbolic selectors. Mounts and path grants use one shortest
matching representative per selector, with read exclusions represented by
absence of a grant. The fixture is a populated snapshot, even for policies
describing initial creation. These are model decisions, not kernel results.
"""

from __future__ import annotations

import json
from collections import Counter
from collections.abc import Callable
from dataclasses import asdict, dataclass, replace
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

from sandbox_verify.completeness.residuals import Glob, ResidualAutomaton, Subpath
from sandbox_verify.eval import TIMING_SAMPLES, _measure
from sandbox_verify.eval.complexity import Distribution
from sandbox_verify.eval.corpus import BenchmarkPolicy, build_benchmark_corpus, parse_selector
from sandbox_verify.eval.tables import HardeningMetricRow
from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLRule,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl
from sandbox_verify.harden import (
    HardeningResult,
    ProtectedPath,
    UsabilityReport,
    WorkspaceOperation,
    evaluate_usability,
    harden_bwrap,
    harden_landlock,
    harden_sbpl,
    operation_allowed,
    render_sbpl,
)
from sandbox_verify.harden.diagnostics import Profile, branches

_BACKENDS = ("sbpl", "bwrap", "landlock")


@dataclass(frozen=True)
class HardeningStudyRow(UsabilityReport):
    benchmark_id: str
    backend: str
    scenario: str
    rules_changed: int
    idempotent_verified: bool
    round_trip_parsed: bool
    transforms_applied: list[str]
    diagnostic_counts_by_severity: dict[str, int]
    protected_ops_total: int
    protected_ops_blocked_before: int
    protected_ops_blocked_after: int
    control_blocked_before: bool
    control_blocked_after: bool
    wall_clock_ms: float


@dataclass(frozen=True)
class HardeningStudyReport:
    rows: tuple[HardeningStudyRow, ...]
    summary: dict[str, dict]

    def to_dict(self) -> dict:
        return {
            "method": {
                "scope": "Static model on populated synthetic snapshots, no kernel execution",
                "lowering": "Symbolic SBPL, one shortest match per selector for path grants",
                "benign": "One read or write per allowed file or subtree, excluding setup",
                "protected": "Write exclusions plus one new protected file per policy",
                "control": "One write to the new file, reported separately from corpus exclusions",
                "shared_ancestor": "New file beside benign work under the first writable subtree",
                "isolated": "Separate writable control file when no writable subtree exists",
                "false_block_rate": "Lost operations divided by previously allowed operations",
                "rule_overhead_ratio": "(after - before) / before",
                "rules_changed": "Unmatched rules counting a replacement once, ignoring order",
                "wall_clock_ms": f"Median of {TIMING_SAMPLES} hardener calls after one warmup",
            },
            "rows": [row.to_dict() for row in self.rows],
            "summary": self.summary,
        }

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), indent=2, sort_keys=True, allow_nan=False) + "\n"


@dataclass(frozen=True)
class _Rule:
    kind: str
    selector: ProtectedPath
    # Concrete path in the abstract policy namespace, independent of the host.
    path: str
    subtree: bool

    @property
    def sample(self) -> str:
        return self.path + "/sample" if self.subtree else self.path


def _project(policy: BenchmarkPolicy) -> tuple[list[_Rule], str, str]:
    machine = ResidualAutomaton(map(parse_selector, policy.selectors))
    rules = []
    for i, (kind, selector) in enumerate(zip(policy.rule_kinds, machine.selectors, strict=True)):
        word = next(
            path for path, output in zip(machine.representatives, machine.outputs) if output[i]
        )
        if isinstance(selector, Glob):
            pattern = ProtectedPath("/" + "/".join(selector.segments), "glob")
            subtree = selector.segments[-1] == "**"
        else:
            subtree = isinstance(selector, Subpath)
            kind_name = "subpath" if subtree else "literal"
            pattern = ProtectedPath("/" + "/".join(selector.path), kind_name)
        rules.append(_Rule(kind, pattern, "/" + "/".join(word), subtree))

    # Apply the same new write restriction to each backend. Never broaden a
    # literal grant to its parent just to manufacture a shared-ancestor case.
    for rule in rules:
        if rule.kind == "WriteAllow" and rule.subtree:
            return rules, rule.path + "/control", "shared_ancestor"
    control = "/control/record"
    rules.append(_Rule("WriteAllow", ProtectedPath(control), control, False))
    return rules, control, "isolated"


def _sbpl(rules: list[_Rule]) -> ParsedSBPLProfile:
    records = [SBPLRule("deny", ["default"])]
    for rule in rules:
        filters = []
        for branch in branches([rule.selector]):
            if branch.regex:
                filters.append(SBPLFilter("regex", branch.regex, is_regex_literal=True))
            else:
                kind = "subpath" if branch.kind == "subpath" else "literal"
                filters.append(SBPLFilter(kind, branch.path))
        action = "allow" if rule.kind.endswith("Allow") else "deny"
        op = "file-read*" if rule.kind.startswith("Read") else "file-write*"
        records.append(SBPLRule(action, [op], filters))
    return parse_sbpl(render_sbpl(ParsedSBPLProfile(version=1, rules=records)))


def _path_profiles(
    rules: list[_Rule], local: Callable[[str], str],
) -> tuple[ParsedBwrapProfile, ExtractedLandlockProfile]:
    argv = []
    abi = 5
    handled = AccessFs.from_all(abi)
    layer = ExtractedLandlockProfile(
        abi, "hard_requirement", handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(),
    )
    for rule in sorted(rules, key=lambda r: r.path.count("/")):
        if rule.kind == "ReadDeny":
            continue
        name = local(rule.path)
        writable = rule.kind == "WriteAllow"
        argv.extend(("--bind" if writable else "--ro-bind", name, name))
        rights = handled if writable else AccessFs.from_read(abi)
        target = "directory" if Path(name).is_dir() else "file"
        if target == "file":
            rights &= AccessFs.from_file(abi)
        layer.rules.append(LandlockRule(
            name, name, int(rights), rights.flag_names(),
            "read_write" if writable else "read_only", target_kind=target, order=len(layer.rules),
        ))
    return parse_bwrap_argv(argv), layer


def _reparse(result: HardeningResult) -> Profile:
    artifact = result.rendered_artifact
    if isinstance(artifact, str):
        return parse_sbpl(artifact)
    if isinstance(artifact, list):
        return parse_bwrap_argv(artifact)
    return ExtractedLandlockProfile.from_dict(json.loads(json.dumps(artifact)))


def _records(profile: Profile) -> Counter:
    # Ignore source locations and order. Size alone misses tightened masks
    # and changes from writable to read-only mounts.
    if isinstance(profile, ParsedSBPLProfile):
        return Counter(rule.raw for rule in profile.rules)
    if isinstance(profile, ParsedBwrapProfile):
        return Counter((m.op, m.src, m.dest) for m in profile.mounts)
    return Counter((r.resolved_path, r.access_mask) for r in profile.rules)


def _measure_pair(
    policy: BenchmarkPolicy,
    scenario: str,
    before: Profile,
    harden: Callable[[Profile], HardeningResult],
    benign: list[WorkspaceOperation],
    protected: list[WorkspaceOperation],
) -> HardeningStudyRow:
    result, elapsed = _measure(partial(harden, before))
    if result.rejected:
        raise ValueError(f"Rejected hardening plan for {policy.benchmark_id}/{result.backend}")
    after = _reparse(result)
    # Re-run the public entry point on the parsed artifact outside the timer.
    # This includes re-preparing filesystem obligations on the same snapshot.
    repeat = harden(after)
    usability = evaluate_usability(before, after, benign)
    unchanged = sum((_records(before) & _records(after)).values())
    larger_count = max(usability.rule_count_before, usability.rule_count_after)
    counts = Counter(d.severity for d in result.diagnostics)
    old = [not operation_allowed(before, op) for op in protected]
    new = [not operation_allowed(after, op) for op in protected]

    return HardeningStudyRow(
        **usability.to_dict(), benchmark_id=policy.benchmark_id, backend=result.backend,
        scenario=scenario, rules_changed=larger_count - unchanged,
        idempotent_verified=(
            result.idempotent_verified and not repeat.rejected
            and repeat.rendered_artifact == result.rendered_artifact
        ),
        round_trip_parsed=after == result.hardened_profile,
        transforms_applied=result.transforms_applied,
        diagnostic_counts_by_severity={s: counts[s] for s in ("info", "warning", "error")},
        protected_ops_total=len(protected), protected_ops_blocked_before=sum(old),
        protected_ops_blocked_after=sum(new), control_blocked_before=old[0],
        control_blocked_after=new[0], wall_clock_ms=elapsed,
    )


def _run_policy(policy: BenchmarkPolicy, root: Path) -> tuple[HardeningStudyRow, ...]:
    rules, control, scenario = _project(policy)

    def local(name: str) -> str:
        return str(root / name.lstrip("/"))

    # Make all parent directories first. A literal may itself be a parent
    # of another literal, in which case it is setup, not a file-write probe.
    files = sorted({rule.sample for rule in rules} | {control})
    for name in files:
        Path(local(name)).parent.mkdir(parents=True, exist_ok=True)
    for name in files:
        path = Path(local(name))
        if not path.is_dir():
            path.touch()

    benign = [
        WorkspaceOperation("read" if rule.kind == "ReadAllow" else "write", rule.sample)
        for rule in rules if rule.kind.endswith("Allow") and rule.sample != control
        and not Path(local(rule.sample)).is_dir()
    ]
    exclusions = [r for r in rules if r.kind == "WriteDeny"]
    protected = [WorkspaceOperation("write", control)]
    protected.extend(WorkspaceOperation("write", r.sample) for r in exclusions)
    sbpl = _sbpl(rules)
    symbolic = [ProtectedPath(control), *(r.selector for r in exclusions)]
    sbpl_row = _measure_pair(
        policy, scenario, sbpl, partial(harden_sbpl, protected_paths=symbolic), benign, protected,
    )

    mounts, layer = _path_profiles(rules, local)
    targets = [local(control), *(local(r.path) for r in exclusions)]
    # The temporary directory itself may include glob metacharacters.
    literals = [ProtectedPath(path) for path in targets]
    operations = [replace(op, path=local(str(op.path))) for op in benign]
    writes = [replace(op, path=local(str(op.path))) for op in protected]
    return (
        sbpl_row,
        _measure_pair(policy, scenario, mounts, partial(harden_bwrap, protected_paths=literals),
                      operations, writes),
        _measure_pair(policy, scenario, layer, partial(harden_landlock, protected_paths=targets),
                      operations, writes),
    )


def _summarize(rows: list[HardeningStudyRow]) -> dict:
    by_scenario = {}
    for scenario in ("isolated", "shared_ancestor"):
        group = [r for r in rows if r.scenario == scenario]
        eligible = sum(r.benign_ops_allowed_before for r in group)
        lost = sum(round(r.false_block_rate * r.benign_ops_allowed_before) for r in group)
        by_scenario[scenario] = {
            "total_policies": len(group), "eligible": eligible, "lost": lost,
            "false_block_rate": lost / eligible if eligible else 0.0,
        }
    total = sum(r.protected_ops_total for r in rows)
    before = sum(r.protected_ops_blocked_before for r in rows)
    after = sum(r.protected_ops_blocked_after for r in rows)
    return {
        "total_policies": len(rows),
        "idempotence_rate": sum(r.idempotent_verified for r in rows) / len(rows),
        "round_trip_rate": sum(r.round_trip_parsed for r in rows) / len(rows),
        "rule_overhead_ratio": asdict(Distribution.of(
            r.rule_overhead_ratio for r in rows if r.rule_overhead_ratio is not None
        )),
        "benign_by_scenario": by_scenario,
        "protected_ops_total": total,
        "protected_blocking_rate_before": before / total,
        "protected_blocking_rate_after": after / total,
        "corpus_write_exclusions": {
            "total": total - len(rows),
            "blocked_before": before - sum(r.control_blocked_before for r in rows),
            "blocked_after": after - sum(r.control_blocked_after for r in rows),
        },
    }


def run_hardening_study() -> HardeningStudyReport:
    """Time only hardening, excluding fixture construction and paired evaluation."""
    rows = []
    for policy in build_benchmark_corpus():
        with TemporaryDirectory() as directory:
            rows.extend(_run_policy(policy, Path(directory).resolve()))
    summary = {b: _summarize([row for row in rows if row.backend == b]) for b in _BACKENDS}
    return HardeningStudyReport(tuple(rows), summary)


def to_hardening_metric_rows(report: HardeningStudyReport) -> tuple[HardeningMetricRow, ...]:
    """Project the measured runs onto the existing Table 3 schema."""
    return tuple(HardeningMetricRow(r.benchmark_id, r.backend, r.rules_changed, r.wall_clock_ms)
                 for r in report.rows)
