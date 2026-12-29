"""Section 5.3, T1. Exact horizons conditional on a supplied finite model.

Each edge costs one request. Observation adequacy, the interpretation of a
request, and depth-preserving lifting are hypotheses, not consequences of
selector minimization. No platform transition rules are assumed here.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from types import MappingProxyType

from .quotient import Edge, Judgment, State, TransitionSystem
from .residuals import PathInput, ResidualAutomaton, Selector, as_path


@dataclass(frozen=True)
class Horizon:
    """First occurrence times and a shared shortest-path tree for a family J."""

    system: TransitionSystem
    edge: bool
    minima: Mapping[Judgment, int]
    _ends: Mapping[Judgment, tuple[State, Edge | None]]

    @property
    def n(self) -> int:
        return len(self.system.distances)

    @property
    def bound(self) -> int:
        return self.n if self.edge else self.n - 1

    @property
    def k(self) -> int:
        return max(self.minima.values(), default=0)

    def witness(self, judgment: Judgment) -> tuple[Edge, ...]:
        """Extract a shortest run, including the observing edge in edge mode."""
        state, last = self._ends[judgment]
        reversed_path = [] if last is None else [last]
        while state != self.system.initial:
            parent = self.system.parents[state]
            reversed_path.append(parent)
            state = parent.src
        return tuple(reversed(reversed_path))

    def metrics(self) -> dict[str, int]:
        return {"N": self.n, "K": self.k, "bound": self.bound}


def horizon(
    system: TransitionSystem,
    judgments: Iterable[Judgment] | None = None,
    *,
    edge: bool = False,
) -> Horizon:
    """Compute K(J). Default to all reachable judgments of the selected kind.

    An explicitly requested J must consist of reachable judgments. In edge
    mode examine *all* edges from reachable states, including non-tree edges.
    BFS visits their sources in nondecreasing distance, so first occurrence
    gives both an upper bound and exclusion of every smaller length.
    """
    wanted = None if judgments is None else frozenset(judgments)
    ends = {}
    minima = {}
    for state, depth in system.distances.items():
        events = system.outgoing[state].values() if edge else (None,)
        for event in events:
            obs = system.observations[state] if event is None else event.observations
            for j in obs:
                if j not in ends and (wanted is None or j in wanted):
                    ends[j] = state, event
                    minima[j] = depth + int(edge)
    if wanted is not None and wanted != minima.keys():
        raise ValueError(f"unreachable judgments: {wanted - minima.keys()!r}")
    return Horizon(system, edge, MappingProxyType(minima), MappingProxyType(ends))


def tight_chain(n: int) -> TransitionSystem:
    """N states, a single decreasing step and a distinguished loop at zero."""
    if n < 1:
        raise ValueError("a system needs an initial state")
    edges = [Edge(i, "step", i - 1) for i in range(n - 1, 0, -1)]
    edges.append(Edge(0, "mark", 0, frozenset({"marked"})))
    return TransitionSystem(n - 1, edges, {0: {"zero"}})


def fixed_f0_chain(n: int) -> TransitionSystem:
    """Start at the bare root. State i is the tree of prefixes of d^i.

    One fresh directory is appended to the unique branch per step. In any
    one-leaf construction height increases by at most one, so this chain
    realizes the lower bound n for the positive depth-n observation.
    """
    if n < 0:
        raise ValueError("negative tree depth")
    edges = (Edge(i, ("mkdir", i + 1), i + 1) for i in range(n))
    return TransitionSystem(0, edges, {n: {"at_depth"}})


OPERATIONS = frozenset(
    {"open_read", "open_write", "create_file", "unlink", "rename", "symlink"}
)
_PROPERTIES = ("read", "write", "P3")


@dataclass(frozen=True)
class InitialCase:
    """One declared initial snapshot and its prepared abstract system.

    The single target has one designated canonical location. Declare every
    other initial name in paths (prefixes are implicit) and at most one
    auxiliary root. Requests are operation symbols or tuples starting with
    one, with opaque parameters. The caller supplies a finite presentation.
    Depth alone leaves even the set of possible names infinite.
    """

    system: TransitionSystem
    target: PathInput
    paths: tuple[PathInput, ...] = ()
    auxiliary_root: PathInput | None = None

    def validate(self, limit: int) -> None:
        names = [self.target, *self.paths]
        if self.auxiliary_root is not None:
            names.append(self.auxiliary_root)
        if any(len(as_path(p)) > limit for p in names):
            raise ValueError("declared initial depth exceeds D_sel + 2")
        for row in self.system.outgoing.values():
            for request in row:
                op = request[0] if isinstance(request, tuple) and request else request
                if op not in OPERATIONS:
                    raise ValueError(f"outside the fragment alphabet: {op!r}")


def fragment_metrics(
    selectors: Iterable[Selector] | ResidualAutomaton,
    cases: Iterable[InitialCase],
    *,
    read: Judgment = "read",
    write: Judgment = "write",
    persistent: Judgment = "P3",
) -> dict:
    """Exact existential lengths over the supplied finite family only.

    Read and write are distinguished edge judgments. The host comparison at
    an admissible stop is an endpoint judgment. The model supplies these
    observations, independent of the spelling of a request. Both access
    judgments can be used for P1. P2 instead compares two Reach profiles.

    For each judgment, k_star minimizes over (F0, trace) jointly. Keep the
    per-F0 minima too, since taking a maximum over F0 changes the quantifier.
    None means no witness in the supplied family, distinct from a zero-cost
    witness. No fixed numerical cutoff enters the calculation.
    """
    machine = (
        selectors if isinstance(selectors, ResidualAutomaton) else ResidualAutomaton(selectors)
    )
    limit = machine.d_sel + 2
    per_initial = []
    for case in cases:
        case.validate(limit)
        events = horizon(case.system, edge=True).minima
        stops = horizon(case.system).minima
        per_initial.append(
            {"read": events.get(read), "write": events.get(write), "P3": stops.get(persistent)}
        )
    return {
        **machine.metrics(),
        "initial_depth_limit": limit,
        "per_initial": per_initial,
        "k_star": {
            key: min((row[key] for row in per_initial if row[key] is not None), default=None)
            for key in _PROPERTIES
        },
    }


def class_metrics(
    selectors: Iterable[Selector],
    models: Mapping[str, Iterable[InitialCase]],
    *,
    read: Judgment = "read",
    write: Judgment = "write",
    persistent: Judgment = "P3",
) -> dict:
    """Tight common cutoff over a finite class sharing a selector family.

    Each model supplies its entire admissible set of initial cases. For a
    judgment j, maximize the existential minimum over models realizing j.
    Every such model has a witness by this bound. An attaining model excludes
    every smaller bound. Report None when no model realizes j.
    """
    machine = ResidualAutomaton(selectors)
    minima = {
        name: fragment_metrics(
            machine, cases, read=read, write=write, persistent=persistent
        )["k_star"]
        for name, cases in models.items()
    }
    bounds, attainers = {}, {}
    for key in _PROPERTIES:
        costs = {name: row[key] for name, row in minima.items() if row[key] is not None}
        bounds[key] = max(costs.values(), default=None)
        attainers[key] = [name for name, cost in costs.items() if cost == bounds[key]]
    return {
        **machine.metrics(),
        "initial_depth_limit": machine.d_sel + 2,
        "per_model": minima,
        "k_star": bounds,
        "attained_by": attainers,
    }
