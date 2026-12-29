"""Exact Myhill-Nerode metrics for the vector of written selector languages."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable
from dataclasses import asdict, dataclass
from math import ceil
from statistics import median

from sandbox_verify.completeness.residuals import Path, ResidualAutomaton

from . import _measure
from .corpus import BenchmarkPolicy, build_benchmark_corpus, parse_selector, pattern_depth


@dataclass(frozen=True)
class ComplexityRow:
    benchmark_id: str
    category: str
    selector_count: int
    max_pattern_depth: int
    residual_count: int
    d_sel: int
    probe_depth: int
    contraction_cases: int
    max_contracted_depth: int
    contraction_verified: bool
    analysis_ms: float

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class Distribution:
    min: float
    median: float
    max: float
    p95: float

    @classmethod
    def of(cls, values: Iterable[float]) -> Distribution:
        """Use the empirical nearest-rank percentile, including for small groups."""
        ordered = sorted(values)
        return cls(ordered[0], median(ordered), ordered[-1], ordered[ceil(.95 * len(ordered)) - 1])


@dataclass(frozen=True)
class GroupStats:
    benchmark_count: int
    max_pattern_depth: Distribution
    d_sel: Distribution
    residual_count: Distribution
    analysis_ms: Distribution


@dataclass(frozen=True)
class ComplexitySummary:
    overall: GroupStats
    by_category: dict[str, GroupStats]

    def to_dict(self) -> dict:
        return asdict(self)


def deep_probes(machine: ResidualAutomaton) -> tuple[Path, ...]:
    """One word per residual reachable at exactly D_sel + 4, including live states.

    At each length, equal residuals have identical successors for every letter.
    Thus we can discard all but the first witness per state at that length.
    """
    frontier = {0: ()}
    for _ in range(machine.d_sel + 4):
        following = {}
        for state, prefix in frontier.items():
            for name, target in zip(machine.alphabet, machine.transitions[state]):
                following.setdefault(target, prefix + (name,))
        frontier = following
    return tuple(frontier.values())


def contract_probe(machine: ResidualAutomaton, path: Path) -> Path:
    """Check loop erasure and, if needed, substitute a shortest equivalent word.

    L3 bounds the shortest representative. Loop erasure alone need only attain
    the weaker state_count - 1 bound. Neither step models filesystem identity.
    """
    state = machine.residual(path)
    reduced = machine.contract_path(path)
    if machine.residual(reduced) != state:
        raise ValueError("loop erasure changed the residual")
    if len(reduced) > machine.d_sel:
        reduced = machine.representatives[state]
    if (len(reduced) > machine.d_sel or machine.residual(reduced) != state
            or machine.membership(reduced) != machine.membership(path)):
        raise ValueError("contraction failed the depth or selector membership check")
    return reduced


def analyze_policy(policy: BenchmarkPolicy) -> ComplexityRow:
    """Measure parsing and exact minimization separately from contraction checks."""
    def analyze() -> tuple[ResidualAutomaton, int]:
        selectors = tuple(map(parse_selector, policy.selectors))
        depth = pattern_depth(selectors, (policy.workspace_root, *policy.aux_roots))
        return ResidualAutomaton(selectors), depth

    (machine, depth), elapsed = _measure(analyze)
    probes = deep_probes(machine)
    longest = max(len(contract_probe(machine, path)) for path in probes)
    return ComplexityRow(
        benchmark_id=policy.benchmark_id,
        category=policy.category,
        selector_count=len(machine.selectors),
        max_pattern_depth=depth,
        residual_count=machine.state_count,
        d_sel=machine.d_sel,
        probe_depth=machine.d_sel + 4,
        contraction_cases=len(probes),
        max_contracted_depth=longest,
        contraction_verified=True,
        analysis_ms=elapsed,
    )


def evaluate_corpus(
    policies: Iterable[BenchmarkPolicy] | None = None,
) -> tuple[ComplexityRow, ...]:
    if policies is None:
        policies = build_benchmark_corpus()
    return tuple(analyze_policy(policy) for policy in policies)


def _group_stats(rows: list[ComplexityRow]) -> GroupStats:
    return GroupStats(
        len(rows),
        Distribution.of(row.max_pattern_depth for row in rows),
        Distribution.of(row.d_sel for row in rows),
        Distribution.of(row.residual_count for row in rows),
        Distribution.of(row.analysis_ms for row in rows),
    )


def summarize_complexity(rows: Iterable[ComplexityRow]) -> ComplexitySummary:
    rows = list(rows)
    if not rows:
        raise ValueError("cannot summarize an empty corpus")
    groups = defaultdict(list)
    for row in rows:
        groups[row.category].append(row)
    return ComplexitySummary(
        _group_stats(rows),
        {category: _group_stats(group) for category, group in groups.items()},
    )
