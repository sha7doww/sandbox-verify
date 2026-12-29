"""RQ4 microbenchmarks on synthetic in-memory policies and finite worlds.

All bounds are exact unrollings (NOOP padding is available). S1 and S3 time
only check(), excluding construction, model validation and counter collection.
S2 additionally measures end-to-end BMC construction and checking. S4 uses the
verifier's public property timers, including any witness preference checks.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from itertools import combinations, product
import platform
from statistics import median, quantiles
from time import perf_counter_ns
from unittest.mock import patch

import z3

from .. import harden, ir
from ..completeness.residuals import Glob, Literal, ResidualAutomaton, contract_path
from ..harden import landlock_hardener as ll
from ..harden.bwrap_hardener import parse_bwrap_argv
from ..harden.sbpl_hardener import parse_sbpl
from ..verifier import (
    BoundedModelChecker, NodeKind, NodeSpec, WorldSpec,
    check_p1_soundness, check_p2_equivalence, check_p3_canonical_closure,
)
from ..verifier.bmc import make_solver
from .plots_data import S1Row, S2Row, S3Row, S4Sample, S4SummaryRow, ScaleReport

BACKENDS = (ir.Backend.SBPL, ir.Backend.BWRAP, ir.Backend.LANDLOCK)
BOUNDS = (1, 2, 3, 4)
RULE_COUNTS = (5, 10, 25, 50, 100)
DEPTHS = (3, 6, 10, 15)
PROFILES = ("raw", "hardened")


def _elapsed(start: int) -> float:
    return (perf_counter_ns() - start) / 1_000_000


def _timed(fn, *args, **kwargs):
    start = perf_counter_ns()
    result = fn(*args, **kwargs)
    return result, _elapsed(start)


def _flat(count: int):
    """One grant per file. The first file is protected, the others are writable."""
    paths = tuple(f"/ws/f{i:03}" for i in range(count))
    world = WorldSpec("flat", (NodeSpec("/ws", NodeKind.DIR), *map(NodeSpec, paths)),
                      free_file_slots=0)
    policy = ir.PolicySpec(write_deny=("literal:" + paths[0],),
                           write_allow=tuple("literal:" + p for p in paths[1:]),
                           protected_canonical_paths=paths[:1])
    return paths, world, policy


def _input(backend: str, paths: tuple[str, ...]):
    if backend == ir.Backend.SBPL:
        return parse_sbpl("\n".join(f'(allow file* (literal "{p}"))' for p in paths))
    if backend == ir.Backend.BWRAP:
        return parse_bwrap_argv(["bwrap", *(arg for p in paths for arg in ("--bind", p, p))])
    if backend != ir.Backend.LANDLOCK:
        raise ValueError(backend)
    rights = ll.AccessFs.READ_FILE | ll.AccessFs.WRITE_FILE
    handled = ll.AccessFs.from_all(5)
    return ll.ExtractedLandlockProfile(
        abi_version=5, compatibility="hard_requirement",
        handled_access_fs=int(handled), handled_access_flags=handled.flag_names(),
        rules=[ll.LandlockRule(p, p, int(rights), rights.flag_names(), "read_write",
                              target_kind="file", order=i) for i, p in enumerate(paths)],
    )


def _harden(backend, profile, target):
    if backend == ir.Backend.SBPL:
        result, ms = _timed(harden.harden_sbpl, profile, protected_paths=(target,))
    elif backend == ir.Backend.BWRAP:
        # These files are already identity-mounted. Protect their destinations.
        result, ms = _timed(harden.harden_bwrap, profile, mask_paths=(target,))
    else:
        # Supply setup metadata for this synthetic snapshot only. Never consult
        # the host /ws. The stock pass still computes all rights and diagnostics.
        files = {r.configured_path for r in profile.rules}

        def lookup(path, *, mutable_dirs):
            if path not in files:
                raise ValueError("unexpected lookup outside synthetic files")
            return path, "file", []

        with patch.object(ll, "_resolve_policy_path_on_fs", lookup):
            result, ms = _timed(harden.harden_landlock, profile, protected_paths=(target,))
    if result.rejected or not result.idempotent_verified:
        raise ValueError(f"{backend} rejected synthetic policy or failed idempotence")
    return result.hardened_profile, ms


def _filter(f):
    """Translate just the SBPL fragment generated here and by the hardener."""
    if f.kind == "require-all":
        return ir.RequireAll(tuple(map(_filter, f.children)))
    if f.kind == "fcntl-command":
        return ir.FcntlCommandFilter(tuple(map(int, f.values)))
    constructors = {"literal": ir.LiteralFilter, "subpath": ir.SubpathFilter,
                    "regex": ir.RegexFilter, "vnode-type": ir.VnodeTypeFilter}
    return constructors[f.kind](f.value)


def _ir(backend, profile, variant):
    if backend == ir.Backend.SBPL:
        rules = []
        for rule in profile.rules:
            (predicate,) = rule.filters
            rules.extend(ir.SBPLRule(rule.action, op, _filter(predicate))
                         for op in rule.operations)
        lowered = ir.SBPLProfile(tuple(rules))
    elif backend == ir.Backend.BWRAP:
        lowered = ir.BwrapProfile(tuple(ir.BwrapMount(m.op.removeprefix("--"), m.dest, m.src)
                                        for m in profile.mounts))
    else:
        lowered = ir.LandlockProfile(
            abi_version=profile.abi_version, handled_access_fs=profile.handled_access_fs,
            rules=tuple(ir.LandlockRule(r.resolved_path, r.access_mask) for r in profile.rules),
        )
    return ir.UnifiedSandboxIR(f"{backend}-{variant}", backend, **{backend: lowered})


def _profiles(backend, source, target):
    hardened, _ = _harden(backend, source, target)
    return {"raw": _ir(backend, source, "raw"),
            "hardened": _ir(backend, hardened, "hardened")}


def _p1(world, policy, profile, k):
    """Use the verifier's transition and P1 goal, without shortest-trace search."""
    checker = BoundedModelChecker(world, policy, profile)
    solver, fs, steps, _ = checker.build(k)
    solver.add(z3.Or([checker.policy_violation(fs, t, step) for t, step in enumerate(steps)]))
    return solver, fs.num_nodes


@dataclass(frozen=True)
class _Measurement:
    status: str
    ms: float
    decisions: int | None
    conflicts: int | None
    propagations: int | None


def _check(solver, expected: str) -> _Measurement:
    answer, ms = _timed(solver.check)
    if str(answer) != expected:
        detail = solver.reason_unknown() if answer == z3.unknown else str(answer)
        raise ValueError(f"expected {expected}, got {detail}")
    if answer == z3.sat:
        # _p1 appends the violation goal last. Check model conversion outside timing.
        assertions = solver.assertions()
        goal = assertions[len(assertions) - 1]
        if not z3.is_true(solver.model().eval(goal, model_completion=True)):
            raise ValueError("SAT model does not satisfy the P1 goal")
    stats = {key: value for key, value in solver.statistics()}
    return _Measurement(str(answer), ms, stats.get("decisions"), stats.get("conflicts"),
                        stats.get("propagations"))


def _paired(left, right, expected, quick, *, plain=False):
    """Alternate order. Each observation uses a fresh solver and identical input per arm."""
    trials = ([], [])
    for i in range(1 if quick else 3):
        for side in (i % 2, 1 - i % 2):
            solver = z3.Solver() if side and plain else make_solver()
            solver.add(right if side else left)
            trials[side].append(_check(solver, expected))
    return trials


def _middle(arm: list[_Measurement]) -> _Measurement:
    # Keep counters from the same check as each reported median.
    return sorted(arm, key=lambda m: m.ms)[len(arm) // 2]


def run_s1(*, quick: bool = False) -> list[S1Row]:
    paths, world, policy = _flat(2)
    rows = []
    for backend in BACKENDS:
        profiles = _profiles(backend, _input(backend, paths), paths[0])
        for variant, profile in profiles.items():
            for k in BOUNDS:
                solver, _ = _p1(world, policy, profile, k)
                query = solver.assertions()
                expected = "sat" if variant == "raw" else "unsat"
                default_runs, plain_runs = _paired(query, query, expected, quick, plain=True)
                fast, plain = _middle(default_runs), _middle(plain_runs)
                rows.append(S1Row(
                    backend, variant, k, fast.status, fast.ms, plain.status, plain.ms,
                    plain.ms / fast.ms, fast.decisions, fast.conflicts, fast.propagations,
                    plain.decisions, plain.conflicts, plain.propagations,
                    list(map(asdict, default_runs)), list(map(asdict, plain_runs)),
                ))
    return rows


def run_s2(*, quick: bool = False) -> list[S2Row]:
    """Vary rules and live files together. No rule is projected out of the BMC."""
    rows = []
    for backend in BACKENDS:
        for count in RULE_COUNTS[:3] if quick else RULE_COUNTS:
            paths, world, policy = _flat(count)
            source = _input(backend, paths)
            profile = _ir(backend, source, "raw")
            rules = profile.bwrap.mounts if profile.bwrap else profile.profile.rules
            if len(rules) != count:
                raise ValueError("unexpected number of lowered grants")

            _, harden_ms = _harden(backend, source, paths[0])

            selectors = tuple(map(Literal, paths))
            dfa, dfa_ms = _timed(ResidualAutomaton, selectors)
            (solver, _), build_ms = _timed(_p1, world, policy, profile, 1)
            result = _check(solver, "sat")
            bmc_ms = build_ms + result.ms
            rows.append(S2Row(backend, len(rules), 1, result.status, bmc_ms, result.ms,
                              harden_ms, dfa_ms, dfa.state_count, dfa.d_sel))
            del solver
    return rows


def _chain(parts: tuple[str, ...]) -> WorldSpec:
    target = "/" + "/".join(parts)
    dirs = [NodeSpec(p, NodeKind.DIR) for p in ir.path_ancestors(target) if p != "/"]
    return WorldSpec("chain", (*dirs, NodeSpec(target)), free_file_slots=0)


def run_s3(*, quick: bool = False) -> list[S3Row]:
    """Compare actual worlds. Equal selector residuals alone do not imply equal BMC results."""
    pattern = "/ws/**/item"
    selectors = (Glob(pattern),)
    dfa = ResidualAutomaton(selectors)
    policy = ir.PolicySpec(write_deny=(pattern,))
    source = parse_sbpl('(allow file* (subpath "/ws"))')
    profiles = _profiles(ir.Backend.SBPL, source, pattern)
    rows = []
    for depth in DEPTHS:
        path = ("ws", *("dir" for _ in range(depth - 2)), "item")
        short = contract_path(path, selectors)
        if (len(short) > dfa.d_sel or dfa.residual(short) != dfa.residual(path)
                or not dfa.membership(path)[0]):
            raise ValueError("invalid contraction for recursive selector")
        for variant, profile in profiles.items():
            full, nodes = _p1(_chain(path), policy, profile, 1)
            small, contracted = _p1(_chain(short), policy, profile, 1)
            expected = "sat" if variant == "raw" else "unsat"
            full_runs, small_runs = _paired(full.assertions(), small.assertions(), expected, quick)
            before, after = _middle(full_runs), _middle(small_runs)
            rows.append(S3Row(
                profile.backend, variant, 1, depth, len(short), dfa.d_sel, nodes, contracted,
                (nodes - contracted) / nodes, before.status, after.status, before.ms,
                after.ms, before.ms / after.ms,
                [m.ms for m in full_runs], [m.ms for m in small_runs],
            ))
    return rows


def summarize_s4(samples: list[S4Sample]) -> list[S4SummaryRow]:
    """Joint groups and both marginals. Percentiles interpolate at (n - 1) * p."""
    groups = {}
    for s in samples:
        for key in ((s.property, s.backend), (s.property, "all"), ("all", s.backend)):
            groups.setdefault(key, []).append(s.solve_ms)
    rows = []
    for (prop, backend), times in sorted(groups.items()):
        p90 = quantiles(times, n=10, method="inclusive")[8] if len(times) > 1 else times[0]
        rows.append(S4SummaryRow(prop, backend, len(times), min(times), median(times),
                                 p90, max(times)))
    return rows


def run_s4(*, quick: bool = False) -> list[S4Sample]:
    """P2 samples are directional searches, attributed to the accepting-side model."""
    paths, world, policy = _flat(2)
    profiles = {b: _profiles(b, _input(b, paths), paths[0]) for b in BACKENDS}
    samples = []

    def record(prop, variant, result, other="", other_variant=""):
        if result.status not in ("sat", "unsat"):
            raise ValueError(f"{prop} inconclusive: {result.detail}")
        samples.append(S4Sample(prop, result.backend, variant, result.k, result.status,
                                result.solve_time_ms, other, other_variant))

    for k in BOUNDS[:1 if quick else 2]:
        for backend, variant in product(BACKENDS, PROFILES):
            profile = profiles[backend][variant]
            for prop, check in (("P1", check_p1_soundness), ("P3", check_p3_canonical_closure)):
                result = check(policy, profile, world=world, min_k=k, max_k=k)
                record(prop, variant, result)
        for a, b in combinations(BACKENDS, 2):
            for left, right in product(PROFILES, repeat=2):
                result = check_p2_equivalence(policy, profiles[a][left], profiles[b][right],
                                              world=world, min_k=k, max_k=k)
                record("P2", left, result.directional_results["a_minus_b"], b, right)
                record("P2", right, result.directional_results["b_minus_a"], a, left)
    return samples


def run_suite(*, quick: bool = False) -> ScaleReport:
    s1 = run_s1(quick=quick)
    s2 = run_s2(quick=quick)
    s3 = run_s3(quick=quick)
    samples = run_s4(quick=quick)
    return ScaleReport(platform.python_version(), z3.get_version_string(), quick,
                       s1, s2, s3, summarize_s4(samples), samples)
