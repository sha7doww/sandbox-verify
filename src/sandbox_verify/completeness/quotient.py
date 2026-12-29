"""Finite partial deterministic systems with explicit observer states (L1, L2).

States, requests and individual judgments are hashable. The caller includes
any history relevant to endpoint equality in the state. An absent edge means
undefined. A defined request with a failed outcome still has an edge of cost 1.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from heapq import heappop, heappush
from types import MappingProxyType

State = Request = Judgment = Hashable
Pair = tuple[Request, Request]
Projection = Mapping[State, State] | Callable[[State], State]


@dataclass(frozen=True)
class Edge:
    src: State
    request: Request
    dst: State
    observations: frozenset[Judgment] = frozenset()

    def __post_init__(self):
        object.__setattr__(self, "observations", frozenset(self.observations))


class TransitionSystem:
    """An explicit graph, including isolated states named in observations.

    A breadth-first tree from initial records shortest paths with ties broken
    by input edge order. Distances and parents omit unreachable states.
    """

    def __init__(
        self,
        initial: State,
        edges: Iterable[Edge],
        observations: Mapping[State, Iterable[Judgment]] | None = None,
    ):
        self.initial = initial
        obs = observations if observations is not None else {}
        rows: dict[State, dict[Request, Edge]] = {initial: {}}
        for edge in edges:
            row = rows.setdefault(edge.src, {})
            if row.setdefault(edge.request, edge) != edge:
                raise ValueError("two outcomes for one state and request")
            rows.setdefault(edge.dst, {})
        for state in obs:
            rows.setdefault(state, {})
        self.outgoing = MappingProxyType({s: MappingProxyType(row) for s, row in rows.items()})
        self.observations = MappingProxyType({s: frozenset(obs.get(s, ())) for s in rows})

        distances = {initial: 0}
        parents = {}
        queue = deque([initial])
        while queue:
            src = queue.popleft()
            for edge in rows[src].values():
                if edge.dst not in distances:
                    distances[edge.dst] = distances[src] + 1
                    parents[edge.dst] = edge
                    queue.append(edge.dst)
        self.distances = MappingProxyType(distances)
        self.parents = MappingProxyType(parents)
        first = {}
        for state, depth in distances.items():
            for judgment in self.observations[state]:
                first.setdefault(judgment, depth)
        self.first_seen = MappingProxyType(first)

    def reach(self, k: int) -> frozenset[Judgment]:
        """Union of endpoint judgments at all lengths from zero through k."""
        if k < 0:
            raise ValueError("negative horizon")
        return frozenset(j for j, d in self.first_seen.items() if d <= k)

    def execute(self, trace: Iterable[Request]) -> State:
        state = self.initial
        for request in trace:
            edge = self.outgoing[state].get(request)
            if edge is None:
                raise ValueError(f"undefined request {request!r} at {state!r}")
            state = edge.dst
        return state


def same_reach(left: TransitionSystem, right: TransitionSystem) -> bool:
    """Exact P2 for every k. A judgment belongs to Reach(k) iff first_seen <= k."""
    return left.first_seen == right.first_seen


def verify_commutation(
    system: TransitionSystem, independence: Iterable[Pair]
) -> frozenset[Pair]:
    """Check both orders at every reachable state for each unordered pair.

    L1 compares endpoints. To distinguish intermediate events an observer must
    update the state. Edge annotations alone are not part of this comparison.
    """
    relation = set()
    for a, b in independence:
        if a == b:
            raise ValueError("independence must be irreflexive")
        if (a, b) in relation:
            continue
        for state in system.distances:
            row = system.outgoing[state]
            ab = system.outgoing[row[a].dst].get(b) if a in row else None
            ba = system.outgoing[row[b].dst].get(a) if b in row else None
            if (ab is None) != (ba is None):
                raise ValueError(f"unequal definedness for {a!r}, {b!r} at {state!r}")
            if ab is not None and ab.dst != ba.dst:
                raise ValueError(f"unequal endpoints for {a!r}, {b!r} at {state!r}")
        relation.update(((a, b), (b, a)))
    return frozenset(relation)


def _ranks(trace: Sequence[Request], order: Sequence[Request]) -> list[int]:
    rank = {a: i for i, a in enumerate(order)}
    if len(rank) != len(order) or not set(trace) <= rank.keys():
        raise ValueError("order must rank each request exactly once")
    return [rank[a] for a in trace]


def _inversions(ranks: Sequence[int]) -> int:
    return sum(ranks[i] > ranks[j] for j in range(len(ranks)) for i in range(j))


@dataclass(frozen=True)
class Normalization:
    trace: tuple[Request, ...]
    endpoint: State
    swaps: tuple[int, ...]  # Left index of each adjacent exchange in order.
    initial_inversions: int
    final_inversions: int


def normalize_trace(
    system: TransitionSystem,
    trace: Sequence[Request],
    independence: Iterable[Pair],
    order: Sequence[Request],
) -> Normalization:
    """L1 reduction with a replayable, strictly decreasing inversion certificate."""
    endpoint = system.execute(trace)
    independent = verify_commutation(system, independence)
    word = list(trace)
    ranks = _ranks(trace, order)
    initial = _inversions(ranks)
    swaps = []
    for j in range(1, len(word)):
        while j and ranks[j - 1] > ranks[j] and (word[j - 1], word[j]) in independent:
            swaps.append(j - 1)
            word[j - 1], word[j] = word[j], word[j - 1]
            ranks[j - 1], ranks[j] = ranks[j], ranks[j - 1]
            j -= 1
    final = _inversions(ranks)
    if initial - final != len(swaps) or system.execute(word) != endpoint:
        raise AssertionError("invalid L1 normalization")
    return Normalization(tuple(word), endpoint, tuple(swaps), initial, final)


def canonical_trace(
    system: TransitionSystem,
    trace: Sequence[Request],
    independence: Iterable[Pair],
    order: Sequence[Request],
) -> tuple[Request, ...]:
    """Lexicographically least linear extension of the dependence order.

    Adjacent inversion reduction alone need not be confluent. Here each
    occurrence must follow all earlier dependent occurrences. The least ready
    occurrence can cross every intervening occurrence by independence.
    """
    endpoint = system.execute(trace)
    independent = verify_commutation(system, independence)
    ranks = _ranks(trace, order)
    pending = [0] * len(trace)
    ready = []
    for j, request in enumerate(trace):
        pending[j] = sum((trace[i], request) not in independent for i in range(j))
        if not pending[j]:
            heappush(ready, (ranks[j], j))
    word = []
    while ready:
        _, i = heappop(ready)
        word.append(trace[i])
        for j in range(i + 1, len(trace)):
            if (trace[i], trace[j]) not in independent:
                pending[j] -= 1
                if not pending[j]:
                    heappush(ready, (ranks[j], j))
    if len(word) != len(trace) or system.execute(word) != endpoint:
        raise AssertionError("invalid linear extension")
    return tuple(word)


class InvalidQuotient(ValueError):
    """A proposed projection fails an L2 obligation."""


def quotient(system: TransitionSystem, q: Projection) -> TransitionSystem:
    """Check all concrete fibers, construct their quotient and verify all k.

    Determinism makes each labeled successor set empty or a singleton. Equal
    dictionaries enforce absence as well as presence, including observable
    edge outcomes. Inspect even unreachable representatives in a fiber.
    """
    project = q if callable(q) else q.__getitem__
    try:
        image = {s: project(s) for s in system.outgoing}
    except KeyError as exc:
        raise InvalidQuotient("projection is not total") from exc
    observations = {}
    rows = {}
    for state, row in system.outgoing.items():
        block = image[state]
        obs = system.observations[state]
        if observations.setdefault(block, obs) != obs:
            raise InvalidQuotient(f"observation mismatch in class {block!r} at {state!r}")
        projected = {
            a: Edge(block, a, image[edge.dst], edge.observations)
            for a, edge in row.items()
        }
        if rows.setdefault(block, projected) != projected:
            raise InvalidQuotient(f"transition lifting fails in class {block!r} at {state!r}")
    edges = (e for row in rows.values() for e in row.values())
    result = TransitionSystem(image[system.initial], edges, observations)
    if not same_reach(system, result):
        raise AssertionError("verified projection changed reachable judgments")
    return result
