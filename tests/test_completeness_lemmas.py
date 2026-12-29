"""Executable checks of Sections 2.1 and 5 in finite mathematical models."""

import json
import re
from itertools import combinations, permutations, product
from random import Random

import pytest

from sandbox_verify.completeness import (
    Edge,
    Glob,
    InitialCase,
    InvalidQuotient,
    Literal,
    ResidualAutomaton,
    Subpath,
    TransitionSystem,
    canonical_trace,
    class_metrics,
    contract_path,
    fixed_f0_chain,
    fragment_metrics,
    horizon,
    normalize_trace,
    quotient,
    same_reach,
    tight_chain,
    verify_commutation,
)


# L3. Independent checks of shortest distances and pairwise distinguishability.

FAMILY = (
    Glob("/**/.git/hooks/**"),
    Glob("/**/.env"),
    Glob("/**/{cache,tmp}/?.{txt,md}"),
)


def assert_minimal(machine):
    states = range(machine.state_count)
    distances = {0: 0}
    for depth in states:
        for i in tuple(distances):
            for j in machine.transitions[i]:
                distances.setdefault(j, depth + 1)
    assert set(distances) == set(states)
    for i, rep in enumerate(machine.representatives):
        assert machine.residual(rep) == i
        assert len(rep) == distances[i]
        assert machine.contract_path(rep) == rep
        for col, name in enumerate(machine.alphabet):
            assert machine.residual(rep + (name,)) == machine.transitions[i][col]
    assert max(distances.values()) == machine.d_sel <= machine.state_count - 1

    # A pair is distinguishable if it has a path in the product graph to
    # unequal outputs. No two distinct residual states may survive this test.
    pairs = set(combinations(states, 2))
    equal = {(i, j) for i, j in pairs if machine.outputs[i] == machine.outputs[j]}
    while equal:
        distinct = pairs - equal
        removed = {
            (i, j)
            for i, j in equal
            if any(
                tuple(sorted((u, v))) in distinct
                for u, v in zip(machine.transitions[i], machine.transitions[j])
            )
        }
        assert removed, f"equivalent states left unmerged: {equal}"
        equal -= removed


@pytest.mark.parametrize(
    "selectors,count,depth",
    [
        ([], 1, 0),
        ([Literal("/")], 2, 1),
        ([Glob(())], 2, 1),
        ([Subpath("/"), Glob("/**/**")], 1, 0),
        ([Literal("/a/b")], 4, 2),
        ([Subpath(("a", "b"))], 4, 2),
        ([Glob("/*")], 3, 2),  # The empty residual first appears at depth 2.
        ([Glob("/{.,..}")], 1, 0),
        ([Glob("/**/leaf")], 2, 1),
        ([Glob("/**/a/**")], 2, 1),
        ([Glob("/**/a/*/**")], 3, 2),  # Two accepting subsets, one accepting residual.
        ([Glob("/**/*/**")], 2, 1),
        ([Glob("/**/a/*")], 4, 2),
        ([Glob("/a/**/b/**/c")], 5, 3),
        ([Glob("/**/{a,b}/**/{a,b}/**")], 3, 2),
        # Empty, /b and /a already realize all three possible vectors.
        ([Glob("/**/a/**"), Glob("/**/{a,b}/**")], 3, 1),
        ([Glob(f"/**/{c}/**") for c in "abcd"], 16, 4),
        # Five classes before the hooks match (base, .git, .env, cache/tmp,
        # file) and four after (no .git memory). .git/hooks/cache/x.md needs 4.
        (FAMILY, 9, 4),
    ],
)
def test_exact_residual_counts_and_depths(selectors, count, depth):
    machine = ResidualAutomaton(selectors)
    assert machine.metrics() == {"D_sel": depth, "residual_count": count}
    assert_minimal(machine)
    assert machine.representatives == ResidualAutomaton(iter(selectors)).representatives


def test_segment_languages_and_quoting():
    machine = ResidualAutomaton(
        [
            Glob("/reports/{draft,{final,r?}}/?.txt"),
            Glob(r"/reports/\{draft\,final\}/\?.txt"),
            Glob("/reports/*/*.{txt,m{d,dx}}"),
            Glob("/reports/**/final/**/?.txt"),
            Literal("/reports/*/?.txt"),
        ]
    )
    assert machine.membership("/reports/final/🐚.txt") == (True, False, True, True, False)
    assert machine.membership("/reports/r中/.txt") == (False, False, True, False, False)
    assert machine.membership("/reports/r中/é.txt") == (True, False, True, False, False)
    assert machine.membership("/reports/r中/e\u0301.txt")[0] is False
    assert machine.membership("/reports/{draft,final}/?.txt") == (False, True, True, False, False)
    assert machine.membership("/reports/*/?.txt") == (False, False, True, False, True)
    assert machine.membership("/reports/final/x.mdx")[2]
    assert machine.membership("/reports/a/final/b/c/λ.txt")[3]
    assert not any(machine.membership("/reports/final/x.txt/more"))
    assert_minimal(machine)


def test_character_partition_and_nonempty_name_constraint():
    machine = ResidualAutomaton(
        [Glob("/*"), Glob("/?"), Glob("/??"), Glob("/a*"), Glob("/*a"), Glob("/.*")]
    )
    expected = {
        (True, len(name) == 1, len(name) == 2, name.startswith("a"),
         name.endswith("a"), name.startswith("."))
        for n in range(1, 5)
        for chars in product(".ab", repeat=n)
        if (name := "".join(chars)) not in {".", ".."}
    }
    assert {machine.membership((letter,)) for letter in machine.alphabet} == expected
    assert len(machine.alphabet) == len(expected)
    assert not any(machine.membership("/"))
    assert machine.membership("/...")[-1]
    assert machine.membership("/\n")[1]
    assert machine.membership("/\U0010ffff")[1]
    assert_minimal(machine)


def test_composed_piece_languages_against_independent_regular_expressions():
    patterns = [
        ("*{a?,b*,{aa,ab}}?", r".*(?:a.|b.*|aa|ab)."),
        ("{*,a}b{b,?}", r"(?:.*|a)b(?:b|.)"),
        ("a{?,{*,x}}*a", r"a(?:.|.*|x).*a"),
        (r"{a\,b,b\*}", r"(?:a,b|b\*)"),
    ]
    machine = ResidualAutomaton(Glob((p,)) for p, _ in patterns)
    for n in range(1, 5):
        for chars in product("abx,\n*", repeat=n):
            name = "".join(chars)
            assert machine.membership((name,)) == tuple(
                re.fullmatch(regex, name, re.DOTALL) is not None for _, regex in patterns
            )
    assert_minimal(machine)


def test_literal_metacharacters_and_duplicate_coordinates():
    selectors = [Literal("/**"), Glob(r"/\*\*"), Glob("/**"), Literal("/**")]
    machine = ResidualAutomaton(selectors)
    assert machine.membership("/**") == (True,) * 4
    assert machine.membership("/x") == (False, False, True, False)
    assert machine.membership("/**/x") == (False, False, True, False)
    assert machine.state_count == 3
    assert ResidualAutomaton([Glob(r"/\\/\*/\?/\{/\}/\,")]).membership(
        ("\\", "*", "?", "{", "}", ",")
    ) == (True,)


@pytest.mark.parametrize(
    "value",
    [
        "a", "/a/", "//", "/x\0", "/\ud800", "/a**b", "/***", "/{x,**}",
        "/{}", "/{a}", "/{a,}", "/{,a}", "/{a,,b}", "/{a,b", "/a,b", "/a}",
        "/{a,b/c}", "/a\\", ("a/b",), ("",),
    ],
)
def test_reject_bad_globs(value):
    with pytest.raises(ValueError):
        Glob(value)


@pytest.mark.parametrize("path", ["", "a", "/.", "/a/..", "/x//y", "/\0", ("/",), ("\udfff",)])
def test_reject_invalid_names_on_input_even_in_dead_state(path):
    machine = ResidualAutomaton([Literal("/")])
    for op in (Literal, Subpath, machine.membership, machine.contract_path):
        with pytest.raises(ValueError):
            op(path)


def test_overlapping_selectors_keep_individual_bits():
    machine = ResidualAutomaton(
        [Subpath("/a"), Glob("/a/**/{x,y}"), Literal("/a/x"), Glob("/**/x")]
    )
    assert machine.membership("/a/x") == (True, True, True, True)
    assert machine.membership("/a/z/x") == (True, True, False, True)
    assert machine.membership("/ab/x") == (False, False, False, True)
    assert machine.membership("/a") == (True, False, False, False)
    assert_minimal(machine)


def family_oracle(path):
    """Direct word predicates independent of NFA construction."""
    return (
        any(pair == (".git", "hooks") for pair in zip(path, path[1:])),
        path[-1:] == (".env",),
        len(path) >= 2 and path[-2] in ("cache", "tmp") and path[-1][1:] in (".txt", ".md"),
    )


def test_loop_erasure_and_suffix_equivalence():
    machine = ResidualAutomaton(FAMILY)
    names = (".git", "hooks", ".env", "tmp", "x.md", "z")
    prefixes = [
        (), ("z",) * 30, (".git", "z", "tmp", "z") * 3,
        (".git", "hooks", "tmp", ".env", ".git", "hooks", "tmp"),
    ]
    for prefix in prefixes:
        short = machine.contract_path(prefix)
        assert contract_path(prefix, FAMILY) == short
        assert machine.residual(prefix) == machine.residual(short)
        for n in range(4):
            for suffix in product(names, repeat=n):
                expected = family_oracle(prefix + suffix)
                assert family_oracle(short + suffix) == expected
                assert machine.membership(short + suffix) == expected
                assert machine.membership(suffix, machine.residual(prefix)) == expected
    assert machine.contract_path("/z/.git/z/.git/hooks/tmp/z") == (".git", "hooks")


def test_seeded_path_contraction_preserves_order_and_all_coordinates():
    random = Random(209)
    alphabet = (".git", "hooks", ".env", "cache", "tmp", "x.md", "π.txt", "aa.txt", "b")
    machine = ResidualAutomaton((*FAMILY, Literal("/cache/x.md"), Subpath("/tmp")))
    for _ in range(250):
        prefix = tuple(random.choices(alphabet, k=random.randrange(40)))
        suffix = tuple(random.choices(alphabet, k=random.randrange(8)))
        short = machine.contract_path(prefix)
        source = iter(prefix)
        assert all(name in source for name in short)
        assert len(short) < machine.state_count
        assert len({machine.residual(short[:i]) for i in range(len(short) + 1)}) == len(short) + 1
        assert machine.residual(prefix) == machine.residual(short)
        full = prefix + suffix
        expected = (*family_oracle(full), full == ("cache", "x.md"), full[:1] == ("tmp",))
        assert machine.membership(full) == machine.membership(short + suffix) == expected


# L1. Each abstract request toggles a different coordinate.


def toggles():
    return TransitionSystem(
        0,
        [Edge(s, a, s ^ (1 << i)) for s in range(8) for i, a in enumerate("abc")],
        {s: {("mask", s)} for s in range(8)},
    )


def inversions(word):
    return sum(a > b for a, b in combinations(word, 2))


@pytest.mark.parametrize("trace", ["", "a", "abc", "cba", "cabcbaacb"])
def test_commuting_trace_has_replayable_termination_certificate(trace):
    system = toggles()
    pairs = list(combinations("abc", 2))
    proof = normalize_trace(system, trace, pairs, "abc")
    word = list(trace)
    assert proof.initial_inversions == inversions(word) == len(proof.swaps)
    assert proof.final_inversions == 0
    for i in proof.swaps:
        count = inversions(word)
        assert (word[i + 1], word[i]) in pairs
        word[i], word[i + 1] = word[i + 1], word[i]
        assert inversions(word) == count - 1
        assert system.execute(word) == proof.endpoint
    assert tuple(word) == proof.trace == tuple(sorted(trace))
    assert canonical_trace(system, trace, pairs, "abc") == proof.trace


def test_nonconfluence_and_canonical_sorting_with_dependencies():
    system = toggles()
    pairs = [("a", "b"), ("b", "c")]
    # c must precede a. Both bca and cab are locally irreducible.
    for word in ("bca", "cab"):
        assert not normalize_trace(system, word, pairs, "abc").swaps
    for word in ("bca", "cab", "cba"):
        assert canonical_trace(system, word, pairs, "abc") == tuple("bca")

    def skeleton(w):
        return [a for a in w if a != "b"]

    words = set(permutations("acbba"))
    for word in words:
        expected = min(w for w in words if skeleton(w) == skeleton(word))
        assert canonical_trace(system, word, pairs, "abc") == expected


def test_commutation_checks_all_reachable_states_and_partiality():
    edges = [Edge(0, "start", 1), Edge(1, "a", 2), Edge(2, "b", 3)]
    with pytest.raises(ValueError, match="definedness"):
        verify_commutation(TransitionSystem(0, edges), [("b", "a")])
    edges.extend([Edge(1, "b", 4), Edge(4, "a", 5)])
    with pytest.raises(ValueError, match="endpoints"):
        verify_commutation(TransitionSystem(0, edges), [("a", "b")])
    # Both orders undefined everywhere reachable. A disconnected pair is irrelevant.
    isolated = TransitionSystem(None, edges)
    assert verify_commutation(isolated, [("a", "b")]) == {("a", "b"), ("b", "a")}
    with pytest.raises(ValueError, match="undefined request"):
        normalize_trace(isolated, "ab", [], "ab")
    with pytest.raises(ValueError, match="order"):
        normalize_trace(toggles(), "bc", [], "abb")
    with pytest.raises(ValueError, match="irreflexive"):
        verify_commutation(toggles(), [("a", "a")])


def test_history_sensitive_observer_changes_independence():
    graph = TransitionSystem(
        None,
        [Edge(s, a, a) for s in (None, "a", "b") for a in ("a", "b")],
    )
    with pytest.raises(ValueError, match="endpoints"):
        normalize_trace(graph, "ba", [("b", "a")], "ab")


# L2. The second bit represents an irrelevant part of the tree.


def test_valid_quotient_preserves_endpoints_edges_and_paths():
    states = list(product(range(2), repeat=2))
    edges = []
    for a, b in states:
        edges.append(Edge((a, b), "flip", (1 - a, b), frozenset({("saw", a)})))
        edges.append(Edge((a, b), "other", (a, 1 - b)))
    graph = TransitionSystem((0, 0), edges, {s: {s[0]} for s in states})
    for q in (lambda s: s[0], {s: s[0] for s in states}):
        small = quotient(graph, q)
        assert (len(graph.distances), len(small.distances)) == (4, 2)
        assert same_reach(graph, small)
        assert graph.reach(0) == small.reach(0) == {0}
        assert graph.reach(10**9) == small.reach(10**9) == {0, 1}
        assert horizon(graph, edge=True).minima == horizon(small, edge=True).minima
        for n in range(6):
            for word in product(("flip", "other"), repeat=n):
                assert graph.execute(word)[0] == small.execute(word)


def test_invalid_observation_or_incomplete_projection_rejected():
    graph = TransitionSystem(0, [Edge(0, "stay", 0), Edge(1, "stay", 1)], {1: {"hidden"}})
    with pytest.raises(InvalidQuotient, match="observation"):
        quotient(graph, lambda s: 0)
    with pytest.raises(InvalidQuotient, match="not total"):
        quotient(graph, {0: 0})


@pytest.mark.parametrize(
    "extra",
    [
        [],  # Missing successor.
        [Edge(1, "a", 1)],  # Wrong class.
        [Edge(1, "b", 2)],  # Wrong request.
        [Edge(1, "a", 2, frozenset({"different"}))],  # Wrong observable outcome.
    ],
)
def test_invalid_lifting_even_when_reach_sets_are_empty(extra):
    graph = TransitionSystem(0, [Edge(0, "a", 2), *extra], {1: ()})
    assert graph.reach(10) == set()
    with pytest.raises(InvalidQuotient, match="lifting"):
        quotient(graph, {0: "x", 1: "x", 2: "y"})


def test_p2_checks_every_horizon_including_zero():
    early = TransitionSystem(0, [Edge(0, "a", 1)], {0: {"yes"}})
    late = TransitionSystem(0, [Edge(0, "a", 1)], {1: {"yes"}})
    assert early.reach(1) == late.reach(1)
    assert early.reach(0) != late.reach(0)
    assert not same_reach(early, late)
    with pytest.raises(ValueError, match="negative"):
        early.reach(-1)
    with pytest.raises(ValueError, match="two outcomes"):
        TransitionSystem(0, [Edge(0, "a", 1), Edge(0, "a", 2)])


# T1. Edge and endpoint observations have different costs.


@pytest.mark.parametrize("n", [1, 2, 4, 5, 23, 1001])
def test_t1_tight_chain(n):
    system = tight_chain(n)
    stops = horizon(system)
    events = horizon(system, edge=True)
    assert stops.n == events.n == n
    assert stops.k == stops.bound == n - 1
    assert events.k == events.bound == n
    assert events.witness("marked") == stops.witness("zero") + (system.outgoing[0]["mark"],)
    for result, key in [(stops, "zero"), (events, "marked")]:
        path = result.witness(key)
        assert len(path) == result.k
        assert system.execute(e.request for e in path) == 0
        assert json.loads(json.dumps(result.metrics()))["K"] == result.k


@pytest.mark.parametrize("depth", [0, 1, 3, 4, 5, 17, 1000])
def test_fixed_initial_tree_lower_bound(depth):
    system = fixed_f0_chain(depth)
    result = horizon(system)
    path = result.witness("at_depth")
    assert result.k == len(path) == depth
    assert all(e.src == i and e.dst == i + 1 for i, e in enumerate(path))
    if depth:
        assert not system.reach(depth - 1)
    assert system.reach(depth) == {"at_depth"}
    if depth > 4:
        assert not system.reach(4)


def test_unreachable_states_empty_family_and_shortcuts():
    system = TransitionSystem(
        0,
        [
            Edge(0, "a", 1), Edge(1, "a", 2), Edge(2, "a", 3),
            Edge(0, "b", 3), Edge(3, "loop", 3, frozenset({"edge"})),
            Edge(4, "a", 5, frozenset({"unreachable"})),
        ],
        {0: {"initial"}, 2: {"both", "late"}, 3: {"both"}, 5: {"absent"}},
    )
    assert horizon(system).metrics() == {"N": 4, "K": 2, "bound": 3}
    selected = horizon(system, {"initial", "both"})
    assert selected.k == 1
    assert selected.witness("initial") == ()
    assert selected.witness("both") == (Edge(0, "b", 3),)
    assert horizon(system, []).k == 0
    assert horizon(system, edge=True).minima == {"edge": 2}
    assert horizon(TransitionSystem(None, []), edge=True).k == 0
    with pytest.raises(ValueError, match="unreachable"):
        horizon(system, ["absent"])
    with pytest.raises(ValueError, match="unreachable"):
        horizon(system, ["unreachable"], edge=True)
    with pytest.raises(ValueError):
        tight_chain(0)
    with pytest.raises(ValueError):
        fixed_f0_chain(-1)


def test_seeded_horizons_against_exact_length_frontiers():
    random = Random(113)
    for n in range(1, 10):
        for _ in range(8):
            graph = TransitionSystem(
                0,
                [
                    Edge(s, a, random.randrange(n), frozenset({random.randrange(n)}))
                    for s in range(n)
                    for a in range(3)
                    if random.random() < 0.7
                ],
                {s: {random.randrange(n)} for s in range(n)},
            )
            # No visited-state pruning. Enumerate endpoints at each exact cost.
            level = {0}
            stops, events = {}, {}
            for k in range(2 * n + 1):
                following = set()
                for s in level:
                    for j in graph.observations[s]:
                        stops.setdefault(j, k)
                    for e in graph.outgoing[s].values():
                        following.add(e.dst)
                        for j in e.observations:
                            events.setdefault(j, k + 1)
                level = following
            for edge, expected in [(False, stops), (True, events)]:
                result = horizon(graph, edge=edge)
                assert result.minima == expected
                assert result.k <= result.bound
                for j, cost in expected.items():
                    path = result.witness(j)
                    assert len(path) == cost
                    end = graph.execute(e.request for e in path)
                    assert j in (path[-1].observations if edge else graph.observations[end])


def test_p1_history_bit_and_p2_enabled_versus_executed():
    # An edge judgment can instead be recorded by adding a history bit.
    simple = TransitionSystem(0, [Edge(0, "a", 0, frozenset({"event"}))], {0: {"enabled"}})
    history = TransitionSystem(
        False, [Edge(False, "a", True), Edge(True, "a", True)], {True: {"event"}}
    )
    assert horizon(simple).minima == {"enabled": 0}
    assert horizon(history).minima == horizon(simple, edge=True).minima == {"event": 1}
    assert horizon(history).bound == horizon(simple, edge=True).bound == 1
    with pytest.raises(InvalidQuotient, match="observation"):
        quotient(history, lambda s: 0)


def inspection_case(fields, initial_mask=0):
    """Positive, finite observer model with one abstract record.

    Inspecting one field sets its bit. The complete mask enables the two
    distinguished accesses. A successful update sets a pending value. Only
    a subsequent inspection certifies the new value at an admissible stop.
    The model deliberately permits repeated inspections in any order.
    """
    full = (1 << fields) - 1
    edges, stops = [], {}
    for mask in range(full + 1):
        state = (mask, "initial")
        for i in range(fields):
            edges.append(Edge(state, ("open_read", i), (mask | (1 << i), "initial")))
        if mask == full:
            pending, certified = (mask, "pending"), (mask, "certified")
            edges.append(Edge(state, "open_read", state, frozenset({"read"})))
            edges.append(Edge(state, "open_write", pending, frozenset({"write"})))
            edges.append(Edge(pending, "open_read", certified))
            stops[certified] = {"P3"}
    return InitialCase(
        TransitionSystem((initial_mask, "initial"), edges, stops),
        target="/record",
        auxiliary_root="/other",
    )


@pytest.mark.parametrize(
    "fields,access,stop",
    [(0, 1, 2), (1, 2, 3), (2, 3, 4), (4, 5, 6)],
)
def test_exact_lengths_in_declared_finite_models(fields, access, stop):
    case = inspection_case(fields)
    # Every missing bit needs a distinct inspection, then the observed edge,
    # then one additional request for certification. This argument is local
    # to this finite model and assumes no uniform 3- or 4-step theorem.
    metrics = fragment_metrics(FAMILY, [case])
    assert metrics["k_star"] == {"read": access, "write": access, "P3": stop}
    assert metrics["initial_depth_limit"] == 6
    assert metrics["residual_count"] == 9
    assert json.loads(json.dumps(metrics)) == metrics
    assert "P3" not in case.system.reach(stop - 1)
    assert "P3" in case.system.reach(stop)
    for j in ("read", "write"):
        assert len(horizon(case.system, edge=True).witness(j)) == access


def test_existential_minima_range_over_initial_states_separately_per_judgment():
    cases = [inspection_case(3, mask) for mask in (0, 1, 3)]
    cases.append(InitialCase(TransitionSystem(0, [Edge(0, "open_read", 0, {"read"})]), "/x"))
    summary = fragment_metrics([], cases)
    assert summary["per_initial"] == [
        {"read": 4, "write": 4, "P3": 5},
        {"read": 3, "write": 3, "P3": 4},
        {"read": 2, "write": 2, "P3": 3},
        {"read": 1, "write": None, "P3": None},
    ]
    assert summary["k_star"] == {"read": 1, "write": 2, "P3": 3}
    assert fragment_metrics([], reversed(cases))["k_star"] == summary["k_star"]


def test_no_witness_zero_cost_and_fragment_domain():
    empty = {"read": None, "write": None, "P3": None}
    assert fragment_metrics([], [])["k_star"] == empty
    graph = TransitionSystem("start", [], {"start": {"changed"}})
    case = InitialCase(graph, "/a/b")
    assert fragment_metrics([], [case])["k_star"] == empty
    assert fragment_metrics([], [case], persistent="changed")["k_star"]["P3"] == 0
    for bad in (
        InitialCase(graph, "/a/b/c"),
        InitialCase(graph, "/a", paths=("/a/b/c",)),
        InitialCase(graph, "/a", auxiliary_root="/a/b/c"),
    ):
        with pytest.raises(ValueError, match="depth"):
            fragment_metrics([], [bad])
        assert fragment_metrics([Literal("/a")], [bad])["initial_depth_limit"] == 3
    with pytest.raises(ValueError, match="alphabet"):
        fragment_metrics([], [InitialCase(fixed_f0_chain(1), "/a")])


def test_tight_class_maximizes_existential_minima_and_records_attainers():
    models = {
        "partial": [inspection_case(4, mask) for mask in (0, 1, 3, 7)],
        "fresh": [inspection_case(2)],
        "mixed": [inspection_case(3, mask) for mask in (0, 1)],
        "empty": [InitialCase(TransitionSystem(0, []), "/record")],
    }
    summary = class_metrics(iter(FAMILY), models)
    assert summary["per_model"]["partial"] == {"read": 2, "write": 2, "P3": 3}
    assert summary["k_star"] == {"read": 3, "write": 3, "P3": 4}
    assert all(names == ["fresh", "mixed"] for names in summary["attained_by"].values())
    assert json.loads(json.dumps(summary)) == summary
    missing = class_metrics([], models, read="unobserved")
    assert missing["k_star"]["read"] is None
    assert missing["attained_by"]["read"] == []
