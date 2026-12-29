"""Offline, single-target P3 scaling and paired hardening measurements.

The bounded workload is a fixed-snapshot slice, separate from the existential
T2 classification. It asks whether *some* protected regular file can be present
and changed under write, unlink and create with immutable ancestors. The same
symbolic target is used throughout a trace. It does not cover moving parents,
aliasing or other targets coupled to the first. Directory probes are included
in the usability workload, not the file benchmark.
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, replace
from functools import lru_cache
from math import ceil
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

import z3

from ..completeness.eligibility import summarize_eligibility
from ..harden import (
    ProtectedPath, evaluate_usability, harden_bwrap, harden_landlock, harden_sbpl,
)
from ..ir import (
    ALL_HANDLED, AccessRequest, BwrapMount, BwrapProfile, LandlockAccess,
    LandlockProfile, LandlockRule, LiteralFilter, Operation, PolicySpec, SubpathFilter,
    SBPLProfile, SBPLRule, UnifiedSandboxIR, VnodeType, path_ancestors, path_parent,
)
from ..verifier import BoundedModelChecker, NodeSpec, Op, WorldSpec
from ..verifier.bmc import make_solver
from .generator import BACKENDS, Workspace, generate_workspaces


def _elapsed(start):
    return (perf_counter_ns() - start) / 1e6


@lru_cache(maxsize=16)
def _file_formula(k: int, present: bool):
    """Compile the backend-independent part of the repository's P3 BMC once.

    The neutral policy supplies only POSIX transitions. At each step intersect
    it with the selected target's backend decisions. A creation already reaches
    P3, so a shortest trace never needs a second operation on a new inode.
    Stuttering extends every shorter witness to k.
    """
    path = "/item"
    world = WorldSpec("file", (NodeSpec(path),) if present else (),
                      absent_paths=() if present else (path,))
    policy = PolicySpec(protected_canonical_paths=(path,))
    neutral = UnifiedSandboxIR("posix", "sbpl", sbpl=SBPLProfile((SBPLRule("allow", "file*"),)))
    checker = BoundedModelChecker(world, policy, neutral)
    solver, fs, steps, _ = checker.build(k)
    write, remove, create = z3.Bools("write remove create")
    created = z3.BoolVal(False)
    for step in steps:
        solver.add(step.arg1 == fs.paths.idx(path), step.arg2 == fs.paths.idx(path),
                   z3.Implies(created, step.op == Op.NOOP),
                   z3.Or(step.op == Op.NOOP, z3.And(write, step.op == Op.OPEN_WRITE),
                         z3.And(remove, step.op == Op.UNLINK),
                         z3.And(create, step.op == Op.CREATE_FILE)))
        created = z3.Or(created, step.op == Op.CREATE_FILE)
    solver.add(checker.canonical_closure_breach(fs, k))
    return z3.And(*solver.assertions())


def _decisions(ir: UnifiedSandboxIR, paths: tuple[str, ...]):
    """Project write-data, remove-file and make-file at every canonical target."""
    if ir.sbpl is not None:
        ops = (Operation.FILE_WRITE_DATA, Operation.FILE_WRITE_UNLINK, Operation.FILE_WRITE_CREATE)
        for path in paths:
            yield tuple(ir.sbpl.permits(AccessRequest(path, op, VnodeType.REGULAR_FILE))
                        for op in ops)
    elif ir.bwrap is not None:
        # Replay once. BwrapProfile.explain replays for every individual lookup.
        mounts = ir.bwrap.effective_vfs()
        for path in paths:
            parent = next((mounts[p] for p in reversed(path_ancestors(path)) if p in mounts), None)
            leaf = mounts.get(path, parent)
            create = bool(parent and parent.writable)
            yield bool(leaf and leaf.writable), create and path not in mounts, create
    else:
        layer = ir.landlock
        for path in paths:
            parent = path_parent(path)
            yield (layer.permits(path, LandlockAccess.WRITE_FILE),
                   layer.permits(parent, LandlockAccess.REMOVE_FILE),
                   layer.permits(parent, LandlockAccess.MAKE_REG))


def _sweep(ir: UnifiedSandboxIR, paths: tuple[str, ...], max_k: int) -> dict:
    start = perf_counter_ns()
    absent = set(ir.policy.nonexistent_targets)
    target = z3.Int("target")
    bits = z3.Bools("present write remove create")
    rows = []
    for i, (path, rights) in enumerate(zip(paths, _decisions(ir, paths), strict=True)):
        flags = (path not in absent, *rights)
        rows.append(z3.And(target == i, *(b if flag else z3.Not(b)
                                         for b, flag in zip(bits, flags))))
    table = z3.Or(rows)
    prepare_ms = _elapsed(start)
    presence = sorted({p not in absent for p in paths})
    checks = []
    for k in range(1, max_k + 1):
        # Exclude one-time template compilation from warm query latencies.
        templates = [(value, _file_formula(k, value)) for value in presence]
        start = perf_counter_ns()
        solver = make_solver()
        solver.add(table, z3.Or([z3.And(bits[0] == value, formula)
                                for value, formula in templates]))
        verdict = solver.check()
        checks.append({"k": k, "verdict": str(verdict), "ms": _elapsed(start)})
    return {"backend": ir.backend, "targets": len(paths), "prepare_ms": prepare_ms,
            "checks": checks}


def _stress_profiles(count: int):
    """A broad grant and R-1 narrower rules. Query every protected leaf."""
    protected = tuple(f"/ws/packages/pkg_{i:04d}/config.ini" for i in range(max(1, count - 1)))
    paths = protected[:count - 1]
    policy = PolicySpec(name=f"stress_{count}", write_deny=protected,
                        protected_canonical_paths=protected)
    sbpl = SBPLProfile((SBPLRule("allow", "file-write*", SubpathFilter("/ws")),
                        *(SBPLRule("deny", "file-write*", LiteralFilter(p)) for p in paths)))
    bwrap = BwrapProfile((BwrapMount("bind", "/ws", "/ws"),
                          *(BwrapMount("ro-bind", p, p) for p in paths)))
    landlock = LandlockProfile(handled_access_fs=ALL_HANDLED, rules=(
        LandlockRule("/ws", ALL_HANDLED),
        *(LandlockRule(p, LandlockAccess.READ_FILE) for p in paths)))
    for profile, backend in zip((sbpl, bwrap, landlock), BACKENDS):
        yield UnifiedSandboxIR(policy.name, backend, policy=policy, **{backend: profile})


def _stress(ir):
    paths = ir.policy.protected_canonical_paths
    size = len(ir.bwrap.mounts if ir.bwrap is not None else ir.profile.rules)
    return {"rules": size, **_sweep(ir, paths, 5)}


def _measure(result, before, benign, protected):
    # Rejected plans have no installed decisions. Never count them as
    # successfully blocking every protected operation.
    after = result.hardened_profile
    row = {"rejected": result.rejected, "idempotent": result.idempotent_verified}
    if result.rejected:
        return row
    usage = evaluate_usability(before, after, benign)
    restricted = evaluate_usability(before, after, protected)
    return {
        **row, **asdict(usage),
        "protected_total": len(protected),
        "protected_blocked_before": len(protected) - restricted.benign_ops_allowed_before,
        "protected_blocked_after": len(protected) - restricted.benign_ops_allowed_after,
        "protected_block_rate": 1 - restricted.benign_ops_allowed_after / len(protected),
    }


def _harden(ws: Workspace):
    policy = ws.policy
    paths = policy.protected_canonical_paths
    selectors = [ProtectedPath(p.removeprefix("subpath:"), "subpath") if p.startswith("subpath:") else p
                 for p in policy.write_deny]
    sbpl = harden_sbpl(ws.parsed_sbpl, selectors)
    measurements = {"sbpl": _measure(sbpl, ws.parsed_sbpl, ws.benign, ws.protected)}

    # Both filesystem-aware hardeners resolve real names. Rebase all paths,
    # including auxiliary roots and probes, into one ephemeral fixture.
    with TemporaryDirectory(prefix="corpus-") as tmp:
        root = Path(tmp).resolve()

        def local(path):
            return str(root / str(path).lstrip("/"))

        for entry in ws.entries:
            path = root / entry.path
            if entry.kind == "dir":
                path.mkdir()
            elif entry.kind == "file":
                path.write_text(entry.content, encoding="utf-8")
            else:
                path.symlink_to(entry.target)

        def rebase(ops):
            return tuple(replace(op, path=local(op.path),
                                 destination=local(op.destination) if op.destination else None)
                         for op in ops)

        benign, protected = rebase(ws.benign), rebase(ws.protected)
        bw = replace(ws.parsed_bwrap, mounts=[
            replace(m, src=local(m.src), dest=local(m.dest)) for m in ws.parsed_bwrap.mounts
        ])
        ll = replace(ws.extracted_landlock, rules=[
            replace(r, configured_path=local(r.configured_path), resolved_path=local(r.resolved_path))
            for r in ws.extracted_landlock.rules
        ])
        targets = tuple(map(local, paths))
        measurements["bwrap"] = _measure(
            harden_bwrap(bw, map(ProtectedPath, targets), tree_root=root), bw, benign, protected)
        measurements["landlock"] = _measure(
            harden_landlock(ll, targets), ll, benign, protected)
    return measurements


def _workspace(job):
    ws, max_k = job
    report = ws.eligibility()
    targets = tuple(op.path for op in ws.protected if op.path in ws.policy.protected_canonical_paths)
    usage = _harden(ws)
    rows = [
        {"policy_id": ws.policy.name, "archetype": ws.archetype, "marker": ws.marker,
         "eligible_k4": report.eligible_k4, "d_sel": report.d_sel,
         "residual_states": report.residual_states, "depth_bound": report.depth_bound,
         "cross_volume": len(set(dict(ws.volumes).values())) > 1,
         **_sweep(ir, targets, max_k), "hardening": usage[ir.backend]}
        for ir in ws.profiles()
    ]
    return report, rows


def _quantiles(values, *, tail=False):
    """Nearest-rank percentiles, including the endpoints."""
    samples = sorted(values)
    if not samples:
        return {}
    return {"min": samples[0],
            **{f"p{p}": samples[ceil(len(samples) * p / 100) - 1]
               for p in ((50, 90, 95, 99) if tail else (50, 90, 95))},
            "max": samples[-1]}


def _performance(rows):
    checks = [check for row in rows for check in row["checks"]]
    duration = sum(c["ms"] for c in checks)
    return {
        "queries": len(checks), "verdicts": dict(Counter(c["verdict"] for c in checks)),
        "latency_ms": _quantiles([c["ms"] for c in checks], tail=True),
        "by_k_ms": {str(k): _quantiles([c["ms"] for c in checks if c["k"] == k], tail=True)
                    for k in sorted({c["k"] for c in checks})},
        "prepare_ms": _quantiles([r["prepare_ms"] for r in rows], tail=True),
        "queries_per_worker_second": 1000 * len(checks) / duration if duration else None,
    }


def _usability(rows):
    measurements = [r["hardening"] for r in rows]
    accepted = [m for m in measurements if not m["rejected"]]

    def total(key):
        return sum(m[key] for m in accepted)

    old = total("benign_ops_allowed_before")
    losses = sum(round(m["false_block_rate"] * m["benign_ops_allowed_before"]) for m in accepted)
    probes = total("protected_total")
    rules = total("rule_count_before")
    return {
        "plans": len(measurements), "rejected": len(measurements) - len(accepted),
        "idempotence_rate": sum(m["idempotent"] for m in measurements) / len(measurements),
        "rule_count_before": rules, "rule_count_after": total("rule_count_after"),
        "rule_overhead_ratio": (total("rule_count_after") - rules) / rules if rules else None,
        "benign_previously_allowed": old, "benign_lost": losses,
        "false_block_rate": losses / old if old else None,
        "protected_total": probes,
        "protected_block_rate_before": total("protected_blocked_before") / probes if probes else None,
        "protected_block_rate": total("protected_blocked_after") / probes if probes else None,
    }


def run_corpus(*, workspaces: int | None = None, seed: int = 2027, max_rules: int | None = None,
               workers: int = 1, max_k: int = 4, full: bool = False) -> dict:
    """Ordered process map. Workers return data only, with no shared solver or files."""
    if workspaces is None:
        workspaces = 200 if full else 12
    if max_rules is None:
        max_rules = 500 if full else 50
    if min(workspaces, max_rules, workers, max_k) < 1:
        raise ValueError("workspaces, max_rules, workers and max_k must be positive")
    grid = (25, 100, 250, 500) if full else (10, 25, 50)
    sizes = sorted({r for r in grid if r <= max_rules} | {max_rules})
    start = perf_counter_ns()
    corpus = generate_workspaces(workspaces, seed)
    tasks = [(w, max_k) for w in corpus]
    stress_jobs = [ir for n in sizes for ir in _stress_profiles(n)]
    if workers == 1:
        results = list(map(_workspace, tasks))
        stress = list(map(_stress, stress_jobs))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(_workspace, tasks))
            stress = list(pool.map(_stress, stress_jobs))
    wall_ms = _elapsed(start)
    reports = [r for r, _ in results]
    rows = [row for _, group in results for row in group]
    summary = summarize_eligibility(reports)
    summary.update({key: _quantiles([getattr(r, key) for r in reports if getattr(r, key) is not None])
                    for key in ("d_sel", "residual_states", "depth_bound")})
    by_backend = {}
    for backend in BACKENDS:
        subset = [row for row in rows if row["backend"] == backend]
        by_backend[backend] = {"bmc": _performance(subset), "hardening": _usability(subset)}
    return {
        "config": {"seed": seed, "workspaces": workspaces, "max_k": max_k, "rules": sizes,
                   "stress_max_k": 5, "workers": workers, "z3": z3.get_version_string()},
        "scope": "Synthetic P3 queries cover writes, unlinking and creation at a single "
                 "regular file with fixed ancestors. Warm timings exclude permission table "
                 "and template preparation. T2 rates describe the declared harness and "
                 "deliberately inserted exclusions. Usability rates exclude rejected plans. "
                 "The results contain no kernel observations.",
        "eligibility": summary, "policies": [r.to_dict() for r in reports],
        "workspaces": rows, "stress": stress, "by_backend": by_backend,
        "corpus_bmc": _performance(rows), "stress_bmc": _performance(stress),
        "by_rules": {str(n): _performance([r for r in stress if r["rules"] == n])
                     for n in sizes},
        "wall_ms": wall_ms,
        "end_to_end_queries_per_second": 1000 * (len(rows) * max_k + len(stress) * 5) / wall_ms,
    }
