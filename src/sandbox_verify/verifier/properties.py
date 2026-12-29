"""The three verification properties, as bounded-model-checking queries.

``P1`` soundness
    Is there a backend-permitted trace of length ``<= k`` that reads or writes a
    resource the declarative policy denies?  Resource identity rides with the
    inode (the path it was *born* at), so relocating a subtree out of a pinned
    prefix does not launder it.

``P2`` cross-backend equivalence
    Is there a concrete workspace operation that one lowered backend accepts and
    another rejects?  Only *policy decisions* are compared; kernel feasibility
    differences (``EXDEV`` across volumes or bind mounts) gate the trace but are
    never reported as divergences.

``P3`` canonical closure
    Is there a reachable final state ``F_k`` in which a protected canonical path
    has a new binding or potentially modified content?  Unlike P1 this is a
    property of the *state*, not of any single step, which is exactly why the
    move-out / write / move-back pattern needs it.

Each ``check_*`` returns a :class:`~sandbox_verify.verifier.bmc.BMCResult`
with a concrete :class:`WitnessTrace`, an ``unsat`` verdict for the requested
interval, or an ``unknown`` diagnostic, plus the Z3 solve time in milliseconds.
"""

from __future__ import annotations

from dataclasses import replace
import re

import z3

from ..ir.policy import PolicySpec, normalize_path, path_parent
from ..ir.unified import Backend, UnifiedSandboxIR
from .bmc import BMCResult, BoundedModelChecker, Observation
from .filesystem import NONE, NodeKind, NodeSpec, SymbolicFilesystem, WorldSpec, required_parents
from .semantics import Access, Op, StepVars, semantics_for

__all__ = [
    "check_p1_soundness",
    "check_p2_equivalence",
    "check_p3_canonical_closure",
    "check_access_reachable",
    "check_resource_write_reachable",
    "check_relocation_reachable",
    "derive_world",
]


# --------------------------------------------------------------------------
# fallback world derivation
# --------------------------------------------------------------------------


def derive_world(policy: PolicySpec, ir: UnifiedSandboxIR) -> WorldSpec:
    """Build a minimal world from the paths a policy and a profile mention.

    Benchmarks pass an explicit :class:`WorldSpec` (which is what makes their
    search space auditable); this fallback exists so the ``check_*`` entry
    points can be called with a policy and an IR alone, for single-step checks.
    """
    paths: set[str] = set()
    for pat in (*policy.read_deny, *policy.write_deny, *policy.read_allow):
        if pat.startswith(("subpath:", "literal:")):
            paths.add(normalize_path(pat.split(":", 1)[1]))
        elif not re.search(r"[*?{]", re.sub(r"\\.", "", pat, flags=re.DOTALL)):
            paths.add(normalize_path(re.sub(r"\\(.)", r"\1", pat, flags=re.DOTALL)))
    paths.update(map(normalize_path, policy.protected_canonical_paths))
    paths.update(map(normalize_path, policy.nonexistent_targets))
    roots = {normalize_path(p) for p in (policy.workspace_root, *policy.extra_writable_roots)}
    paths.update(roots)

    if ir.backend == Backend.SBPL and ir.sbpl is not None:
        for rule in ir.sbpl.rules:
            data = rule.filter.to_dict()
            if "path" in data:
                paths.add(normalize_path(data["path"]))
    elif ir.backend == Backend.BWRAP and ir.bwrap is not None:
        for mount in ir.bwrap.mounts:
            paths.add(normalize_path(mount.dest))
    elif ir.backend == Backend.LANDLOCK and ir.landlock is not None:
        for rule in ir.landlock.rules:
            paths.add(normalize_path(rule.path))

    absent = {normalize_path(p) for p in policy.nonexistent_targets}
    # Only present paths require live ancestors. An absent creation target
    # still identifies an existing parent as a directory.
    paths.update(required_parents(sorted(paths - absent), absent))
    initial = []
    for p in sorted(paths - absent - {"/"}):
        is_dir = p in roots or any(q.startswith(p + "/") for q in paths)
        initial.append(NodeSpec(p, NodeKind.DIR if is_dir else NodeKind.FILE))
    return WorldSpec(
        name=f"derived:{ir.name}",
        initial=tuple(initial),
        absent_paths=tuple(sorted(absent)),
        free_file_slots=1,
    )


def _world_for(policy: PolicySpec, ir: UnifiedSandboxIR, world: WorldSpec | None) -> WorldSpec:
    return world if world is not None else derive_world(policy, ir)


# --------------------------------------------------------------------------
# P1 -- soundness
# --------------------------------------------------------------------------


def check_p1_soundness(
    policy: PolicySpec,
    ir: UnifiedSandboxIR,
    max_k: int = 4,
    *,
    world: WorldSpec | None = None,
    min_k: int = 1,
    fcntl_commands: tuple[int, ...] = (),
) -> BMCResult:
    """Search for a ``k``-step trace that reads a ReadDeny or writes a WriteDeny resource."""
    world = _world_for(policy, ir, world)
    bmc = BoundedModelChecker(world, policy, ir, fcntl_commands=fcntl_commands)

    def goal(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> list[Observation]:
        return [obs for t, sv in enumerate(steps) for obs in bmc.policy_observations(fs, t, sv)]

    def prefer_direct_access(fs, steps, k):
        # Keep a one-step data witness stable when unlink or rename is also
        # possible. A transfer-only counterexample remains a valid result.
        if k != 1:
            return z3.BoolVal(True)
        return z3.Or(steps[0].op == Op.OPEN_READ, steps[0].op == Op.OPEN_WRITE)

    result = bmc.search("P1 soundness", goal, max_k, min_k=min_k, prefer=prefer_direct_access)
    if result.unsat and not any(policy.read_denied(p) or policy.write_denied(p)
                                for p in world.all_declared_paths() + ["/"]):
        result.detail += " (empty coverage: no declared path matches an effective exclusion)"
    return result


# --------------------------------------------------------------------------
# P2 -- cross-backend equivalence
# --------------------------------------------------------------------------


def _divergence_at(
    fs: SymbolicFilesystem,
    t: int,
    sv: StepVars,
    sem_a,
    sem_b,
    workspace_root: str,
) -> list[Observation]:
    lookup = fs.canonical_lookup_path(t, sv.arg1)
    ws = fs.paths.under(workspace_root)

    def diverge(access, path, **kwargs):
        return z3.And(sem_a.permits(fs, t, access, path, **kwargs),
                      z3.Not(sem_b.permits(fs, t, access, path, **kwargs)))

    # The transition already establishes the host's entry and transfer checks.
    src = fs.select_occ(t, sv.arg1)
    dst = fs.select_occ(t, sv.arg2)
    unlink = z3.Not(sem_b.permits_entry(fs, t, Access.WRITE_UNLINK, sv.arg1, src))
    terms = [
        (Op.OPEN_READ, lookup, diverge(Access.READ_DATA, lookup, kind=NodeKind.FILE)),
        (Op.OPEN_WRITE, lookup, diverge(Access.WRITE_DATA, lookup, kind=NodeKind.FILE)),
        (Op.UNLINK, sv.arg1, unlink),
        (Op.RENAME, sv.arg1, unlink),
        (Op.RENAME, sv.arg2, z3.Or(
            z3.Not(sem_b.permits_entry(fs, t, Access.WRITE_CREATE, sv.arg2, src)),
            z3.And(dst != NONE, z3.Not(sem_b.permits_entry(
                fs, t, Access.WRITE_UNLINK, sv.arg2, dst))),
            z3.Not(sem_b.rename_permitted(fs, t, sv.arg1, sv.arg2)))),
        (Op.LINK, sv.arg1, z3.Not(sem_b.rename_permitted(fs, t, sv.arg2, sv.arg1))),
    ]
    for op, kind in ((Op.CREATE_FILE, NodeKind.FILE), (Op.MKDIR, NodeKind.DIR),
                     (Op.SYMLINK, NodeKind.SYMLINK), (Op.LINK, NodeKind.FILE)):
        terms.append((op, sv.arg1, diverge(Access.WRITE_CREATE, sv.arg1, kind=kind)))
    in_scope = fs.select_in(sv.arg1, ws)
    return [Observation(z3.And(in_scope, sv.op == op, condition), path, t + 1)
            for op, path, condition in terms]


def check_p2_equivalence(
    policy: PolicySpec,
    ir_a: UnifiedSandboxIR,
    ir_b: UnifiedSandboxIR,
    max_k: int = 4,
    *,
    world: WorldSpec | None = None,
    min_k: int = 1,
    both_directions: bool = True,
) -> BMCResult:
    """Check A minus B and optionally B minus A, retaining each directional result."""
    world = _world_for(policy, ir_a, world)
    attempts = {"a_minus_b": (ir_a, ir_b)}
    if both_directions:
        attempts["b_minus_a"] = (ir_b, ir_a)

    def prefer_data_access(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> z3.BoolRef:
        # Prefer a direct read/write disagreement when the same bound also
        # admits a namespace change, without excluding metadata-only divergences.
        return z3.And([z3.Or(sv.op == Op.OPEN_READ, sv.op == Op.OPEN_WRITE) for sv in steps])

    total = 0.0
    per_k: dict[int, float] = {}
    results: dict[str, BMCResult] = {}
    unknowns: list[str] = []
    for key, (host, other) in attempts.items():
        bmc = BoundedModelChecker(world, policy, host)

        def goal(
            fs: SymbolicFilesystem,
            steps: list[StepVars],
            k: int,
            host=host,
            other=other,
        ) -> list[Observation]:
            sem_a = semantics_for(host, fs.paths)
            sem_b = semantics_for(other, fs.paths)
            return [obs for t, sv in enumerate(steps)
                    for obs in _divergence_at(fs, t, sv, sem_a, sem_b, policy.workspace_root)]

        result = bmc.search("P2 equivalence", goal, max_k, min_k=min_k, prefer=prefer_data_access)
        total += result.solve_time_ms
        for k, ms in result.per_k_ms.items():
            per_k[k] = per_k.get(k, 0.0) + ms
        direction = f"{host.name} accepts / {other.name} rejects"
        if result.sat:
            assert result.witness is not None
            result.witness.comparison_backend = other.backend
            result.witness.direction = direction
            result.witness.violated_rule = (
                result.witness.violated_rule or f"divergence: {direction}"
            )
        elif result.status == "unknown":
            reason = result.detail or "no reason provided"
            unknowns.append(f"{key} ({direction}) UNKNOWN ({reason})")
        results[key] = result

    # One witness refutes equivalence. Every requested search must refute
    # divergence before the aggregate can be UNSAT.
    priority = {"unsat": 0, "unknown": 1, "sat": 2}
    selected = max(results.values(), key=lambda r: priority[r.status])
    if selected.sat:
        assert selected.witness is not None
        detail = selected.witness.direction
    elif selected.status == "unknown":
        detail = " | ".join(unknowns)
    elif both_directions:
        detail = f"{ir_a.name} and {ir_b.name} agree on all workspace steps with k<={max_k}"
    else:
        detail = (
            f"no workspace step accepted by {ir_a.name} and rejected by {ir_b.name} "
            f"with k<={max_k}"
        )
    return replace(
        selected, solve_time_ms=total, per_k_ms=per_k, detail=detail, directional_results=results
    )


# --------------------------------------------------------------------------
# P3 -- canonical closure
# --------------------------------------------------------------------------


def check_p3_canonical_closure(
    policy: PolicySpec,
    ir: UnifiedSandboxIR,
    max_k: int = 4,
    *,
    world: WorldSpec | None = None,
    min_k: int = 1,
    fcntl_commands: tuple[int, ...] = (),
) -> BMCResult:
    """Search for a changed present binding or dirty inode at a protected name."""
    world = _world_for(policy, ir, world)
    bmc = BoundedModelChecker(world, policy, ir, fcntl_commands=fcntl_commands)

    def goal(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> list[Observation]:
        return bmc.canonical_observations(fs, k)

    return bmc.search("P3 canonical closure", goal, max_k, min_k=min_k)


# --------------------------------------------------------------------------
# non-vacuity helpers
# --------------------------------------------------------------------------


def check_access_reachable(
    policy: PolicySpec,
    ir: UnifiedSandboxIR,
    path: str,
    operation: int,
    max_k: int = 1,
    *,
    world: WorldSpec | None = None,
    fcntl_command: int | None = None,
    fcntl_commands: tuple[int, ...] = (),
) -> BMCResult:
    """Can the agent actually perform *operation* on *path*?  (Non-vacuity check.)

    A profile that denies everything trivially satisfies P1/P2/P3, so every
    ``unsat`` claim about a hardened profile is paired with a ``sat`` claim here.
    """
    world = _world_for(policy, ir, world)
    cmds = fcntl_commands or ((fcntl_command,) if fcntl_command is not None else ())
    bmc = BoundedModelChecker(world, policy, ir, fcntl_commands=cmds)

    def goal(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> list[Observation]:
        idx = fs.paths.idx(path)
        hits = []
        for t, sv in enumerate(steps):
            terms = [sv.op == operation, sv.arg1 == idx]
            if operation == Op.FCNTL_OP and fcntl_command is not None:
                terms.append(fs.select_in(sv.cmd, [i for i, cmd in enumerate(cmds)
                                                  if cmd == fcntl_command]))
            hits.append(Observation(z3.And(terms), sv.arg1, t + 1))
        return hits

    return bmc.search(f"reachable:{path}", goal, max_k)


def check_resource_write_reachable(
    policy: PolicySpec,
    ir: UnifiedSandboxIR,
    origin_path: str,
    max_k: int = 3,
    *,
    world: WorldSpec | None = None,
) -> BMCResult:
    """Can the *inode born at* ``origin_path`` ever be written?

    This is the query that decides Landlock ``REFER`` monotonicity.  Asking it in
    terms of the inode rather than an address is the point: a successful
    same-directory rename can put an inode at a permissive *address* without
    granting it any new right, because the ``PathBeneath`` rule travels with the
    inode it was bound to.  Only an actual gain of ``WRITE_FILE`` counts.
    """
    world = _world_for(policy, ir, world)
    bmc = BoundedModelChecker(world, policy, ir)

    def goal(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> list[Observation]:
        idx = fs.paths.idx(origin_path)
        terms = []
        for t, sv in enumerate(steps):
            inode = fs.deref_inode(t, fs.resolve(t, sv.arg1))
            born = fs.select_node_field(inode, fs.canon[t])
            terms.append(Observation(z3.And(sv.op == Op.OPEN_WRITE, born == idx), born, t + 1))
        return terms

    return bmc.search(f"writable:{origin_path}", goal, max_k)


def check_relocation_reachable(
    policy: PolicySpec,
    ir: UnifiedSandboxIR,
    source: str,
    destination: str,
    max_k: int = 2,
    *,
    world: WorldSpec | None = None,
) -> BMCResult:
    """Can the inode born at *source* end up living at the *address* *destination*?

    A same-directory rename can replace an empty sibling directory. The
    resulting address change alone does not indicate a gain of permissions.

    Reporting that as a REFER violation would be a false positive, so the
    monotonicity verdict is taken from :func:`check_resource_write_reachable`,
    which asks whether the inode ever gains ``WRITE_FILE``.  This function stays
    as the control that demonstrates the difference.
    """
    world = _world_for(policy, ir, world)
    bmc = BoundedModelChecker(world, policy, ir)

    def goal(fs: SymbolicFilesystem, steps: list[StepVars], k: int) -> list[Observation]:
        src = fs.paths.idx(source)
        dst = fs.paths.idx(destination)
        occ = fs.occ(k, dst)
        return [Observation(z3.And(occ != NONE, fs.select_node_field(occ, fs.canon[k]) == src),
                            dst)]

    return bmc.search(f"relocatable:{source}->{destination}", goal, max_k)


def parent_of(path: str) -> str:
    return path_parent(path)
