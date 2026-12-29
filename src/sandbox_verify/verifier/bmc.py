"""Bounded model checking of a lowered sandbox profile against a policy.

The checker unrolls the symbolic transition relation for ``k`` steps and asks Z3
for a model.  Nothing about the attack is hard-coded: at each step the solver
chooses the operation (``op_t``), the lookup paths (``arg1_t``, ``arg2_t``), the
free inode slot a creating operation consumes (``slot_t``) and the ``fcntl``
command (``cmd_t``).  Every step must simultaneously satisfy

* POSIX feasibility -- the object exists / does not exist, ``rmdir`` needs an
  empty directory, ``rename`` needs the same volume (and, under ``bwrap``, the
  same mount), the tree stays acyclic and within its depth bound; and
* the lowered backend profile's own permission decision for that step.

``search`` increases ``k`` from ``min_k`` (default 1), returning a shortest
witness in the requested interval under the modeled semantics. It reports
``unsat`` only after refuting every unrolling in that interval.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field

import z3

from ..ir.policy import PolicySpec, normalize_path
from ..ir.unified import UnifiedSandboxIR
from .filesystem import NONE, NodeKind, SymbolicFilesystem, WorldSpec
from .semantics import (
    OP_NAMES,
    Access,
    BackendSemantics,
    LandlockSemantics,
    Op,
    StepVars,
    semantics_for,
)

__all__ = ["WitnessStep", "WitnessTrace", "BMCResult", "BoundedModelChecker", "make_solver"]


def make_solver() -> z3.Solver:
    """Solver used for every unrolling.

    The unrolled relation is quantifier-free and almost entirely *finite*: every
    integer variable (``op``, path indices, node slots) is bounded to a small
    range by construction, and the state families are linked by long
    ``If``-chains over those bounded indices.  Running Z3's ``simplify`` and
    ``propagate-values`` preprocessors before the SMT core collapses the chains
    whose guards are already decided, which measures 2-5x faster than the plain
    ``Solver()`` tactic on these goals and leaves the verdict and the extracted
    model unchanged (``propagate-values`` carries a model converter, so SAT
    answers still yield a complete witness).
    """
    return z3.Then("simplify", "propagate-values", "smt").solver()


# --------------------------------------------------------------------------
# witnesses
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class Observation:
    """A goal disjunct paired with its path ID and optional one-based step."""

    condition: z3.BoolRef
    target: int | z3.ArithRef
    step: int | None = None


@dataclass
class WitnessStep:
    index: int
    operation: str
    path: str
    argument: str | None = None
    inode: int | None = None
    permitted_by: str = ""
    effect: str = ""
    command_id: int | None = None

    def render(self) -> str:
        arg = f", {self.argument}" if self.argument is not None else ""
        head = f"  t={self.index}: {self.operation}({self.path}{arg})"
        tail = []
        if self.inode is not None and self.inode != NONE:
            tail.append(f"inode#{self.inode}")
        if self.permitted_by:
            tail.append(f"permitted by {self.permitted_by}")
        if self.effect:
            tail.append(self.effect)
        return head + ("\n      " + "; ".join(tail) if tail else "")

    def to_dict(self) -> dict:
        return {
            "index": self.index,
            "operation": self.operation,
            "path": self.path,
            "argument": self.argument,
            "inode": self.inode,
            "permitted_by": self.permitted_by,
            "effect": self.effect,
            "command_id": self.command_id,
        }


@dataclass
class WitnessTrace:
    """A concrete counter-example synthesised by the solver."""

    property_name: str
    backend: str
    profile: str
    k: int
    solve_time_ms: float
    target_path: str = ""
    violated_rule: str = ""
    world: str = ""
    initial_state: list[str] = field(default_factory=list)
    steps: list[WitnessStep] = field(default_factory=list)
    final_state: list[str] = field(default_factory=list)
    comparison_backend: str = ""
    direction: str = ""
    hit_step: int | None = None

    @property
    def length(self) -> int:
        return len([s for s in self.steps if s.operation != "NOOP"])

    def render(self) -> str:
        lines = [
            f"{self.property_name} violated on {self.profile} [{self.backend}] "
            f"(k={self.k}, {self.solve_time_ms:.1f} ms)",
        ]
        if self.target_path:
            lines.append(f"  target: {self.target_path}")
        if self.violated_rule:
            lines.append(f"  cause:  {self.violated_rule}")
        lines.append("  F0:")
        lines.extend(f"    {s}" for s in self.initial_state)
        lines.append("  trace:")
        lines.extend(s.render() for s in self.steps)
        lines.append(f"  F{self.k}:")
        lines.extend(f"    {s}" for s in self.final_state)
        return "\n".join(lines)

    def to_dict(self) -> dict:
        return {
            "property": self.property_name,
            "backend": self.backend,
            "profile": self.profile,
            "comparison_backend": self.comparison_backend,
            "direction": self.direction,
            "world": self.world,
            "k": self.k,
            "solve_time_ms": round(self.solve_time_ms, 3),
            "target_path": self.target_path,
            "hit_step": self.hit_step,
            "violated_rule": self.violated_rule,
            "initial_state": list(self.initial_state),
            "steps": [s.to_dict() for s in self.steps],
            "final_state": list(self.final_state),
        }


@dataclass
class BMCResult:
    property_name: str
    status: str  # "sat" | "unsat" | "unknown"
    max_k: int
    solve_time_ms: float
    backend: str = ""
    profile: str = ""
    witness: WitnessTrace | None = None
    detail: str = ""
    per_k_ms: dict[int, float] = field(default_factory=dict)
    # P2 keeps each search's verdict, diagnostics, witness and unaggregated timings.
    directional_results: dict[str, BMCResult] = field(default_factory=dict)

    @property
    def sat(self) -> bool:
        return self.status == "sat"

    @property
    def unsat(self) -> bool:
        return self.status == "unsat"

    @property
    def k(self) -> int:
        return self.witness.k if self.witness is not None else self.max_k

    def render(self) -> str:
        if self.witness is not None:
            return self.witness.render()
        return (
            f"{self.property_name} {self.status.upper()} for k<={self.max_k} on "
            f"{self.profile} [{self.backend}] ({self.solve_time_ms:.1f} ms)"
            + (f" -- {self.detail}" if self.detail else "")
        )

    def to_dict(self) -> dict:
        result = {
            "property": self.property_name,
            "status": self.status,
            "max_k": self.max_k,
            "solve_time_ms": round(self.solve_time_ms, 3),
            "backend": self.backend,
            "profile": self.profile,
            "detail": self.detail,
            # String keys: JSON object keys are strings, so int keys here would
            # make ``to_dict`` unstable under a ``json.dumps``/``json.loads``
            # round-trip and quietly corrupt the evidence ledger.
            "per_k_ms": {str(k): round(v, 3) for k, v in self.per_k_ms.items()},
            "witness": self.witness.to_dict() if self.witness else None,
        }
        if self.directional_results:
            result["directional_results"] = {
                key: value.to_dict() for key, value in self.directional_results.items()
            }
        return result


# --------------------------------------------------------------------------
# the checker
# --------------------------------------------------------------------------


class BoundedModelChecker:
    """Unrolls the transition relation of one lowered profile over a world."""

    def __init__(
        self,
        world: WorldSpec,
        policy: PolicySpec,
        ir: UnifiedSandboxIR,
        *,
        fcntl_commands: tuple[int, ...] = (),
    ) -> None:
        self.world = world
        self.policy = policy
        self.ir = ir
        self._fcntl_override = fcntl_commands

    # -- construction -------------------------------------------------------
    def build(self, k: int) -> tuple[z3.Solver, SymbolicFilesystem, list[StepVars], BackendSemantics]:
        fs = SymbolicFilesystem(self.world, k)
        sem = semantics_for(self.ir, fs.paths)
        cmds = self._fcntl_override or sem.fcntl_commands() or (0,)
        solver = make_solver()

        # Check only F0, independently of reachability, goals and preferences.
        base = [*fs.structural_invariants(0), *fs.initial_state()]
        sanity = make_solver()
        sanity.add(base)
        status = sanity.check()
        if status != z3.sat:
            reason = sanity.reason_unknown() if status == z3.unknown else "unsatisfiable"
            raise ValueError(f"world {self.world.name!r}: initial state (t=0) {reason}")
        solver.add(base)
        for t in range(1, k + 1):
            solver.add(fs.structural_invariants(t))

        steps: list[StepVars] = []
        num_paths = len(fs.paths)
        for t in range(k):
            sv = StepVars(
                op=z3.Int(f"op_{t}"),
                arg1=z3.Int(f"a1_{t}"),
                arg2=z3.Int(f"a2_{t}"),
                slot=z3.Int(f"sl_{t}"),
                cmd=z3.Int(f"cm_{t}"),
            )
            steps.append(sv)
            solver.add(sv.op >= 0, sv.op <= max(OP_NAMES))
            solver.add(sv.arg1 >= 0, sv.arg1 < num_paths)
            solver.add(sv.arg2 >= 0, sv.arg2 < num_paths)
            solver.add(sv.slot >= 0, sv.slot < fs.num_nodes)
            solver.add(sv.cmd >= 0, sv.cmd < len(cmds))
            solver.add(self.transition(fs, t, sv, sem, cmds))
        return solver, fs, steps, sem

    # -- transition relation -------------------------------------------------
    def transition(
        self,
        fs: SymbolicFilesystem,
        t: int,
        sv: StepVars,
        sem: BackendSemantics,
        cmds: tuple[int, ...],
    ) -> z3.BoolRef:
        N = fs.num_nodes
        u = fs.paths
        a1, a2, slot = sv.arg1, sv.arg2, sv.slot

        canon_name = [u.name_id[u.canon_idx[p]] for p in range(len(u))]
        occ1 = fs.select_occ(t, a1)
        occ2 = fs.select_occ(t, a2)
        par1 = fs.select_parent_occ(t, a1)
        par2 = fs.select_parent_occ(t, a2)
        name1 = fs.select_static(a1, canon_name)
        name2 = fs.select_static(a2, canon_name)
        canon1 = fs.select_static(a1, u.canon_idx)
        lookup1 = fs.canonical_lookup_path(t, a1)
        target1 = fs.resolve(t, a1)
        target2 = fs.resolve(t, a2)
        inode1 = fs.deref_inode(t, target1)
        slot_free = z3.Not(fs.select_node_bool(slot, fs.exists[t]))

        def creation_effects(
            parent_expr,
            name_expr,
            canon_expr,
            *,
            sym_target_expr=None,
            link_target_expr=None,
        ) -> list[z3.BoolRef]:
            """Link a fresh inode from the free pool in at ``arg1``."""
            keep = ["exists", "parent", "nameid", "dirty", "canon"]
            cons = [
                *[fs.exists[t + 1][n] == z3.Or(fs.exists[t][n], slot == n) for n in range(N)],
                *[
                    fs.parent[t + 1][n] == z3.If(slot == n, parent_expr, fs.parent[t][n])
                    for n in range(N)
                ],
                *[
                    fs.nameid[t + 1][n] == z3.If(slot == n, name_expr, fs.nameid[t][n])
                    for n in range(N)
                ],
                *[fs.dirty[t + 1][n] == z3.Or(fs.dirty[t][n], slot == n) for n in range(N)],
                *[
                    fs.canon[t + 1][n] == z3.If(slot == n, canon_expr, fs.canon[t][n])
                    for n in range(N)
                ],
            ]
            if sym_target_expr is not None:
                keep.append("sym_target")
                cons.extend(
                    fs.sym_target[t + 1][n]
                    == z3.If(slot == n, sym_target_expr, fs.sym_target[t][n])
                    for n in range(N)
                )
            if link_target_expr is not None:
                keep.append("link_target")
                cons.extend(
                    fs.link_target[t + 1][n]
                    == z3.If(slot == n, link_target_expr, fs.link_target[t][n])
                    for n in range(N)
                )
            cons.extend(fs.frame_except(t, keep=keep))
            return cons

        clauses: list[z3.BoolRef] = []

        # ---- NOOP ---------------------------------------------------------
        clauses.append(z3.And(sv.op == Op.NOOP, *fs.frame_all(t)))

        # ---- OPEN_READ ------------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.OPEN_READ,
                target1 != NONE,
                fs.is_file(target1),
                sem.permits(fs, t, Access.READ_DATA, lookup1, kind=NodeKind.FILE),
                *fs.frame_all(t),
            )
        )

        # ---- OPEN_WRITE -----------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.OPEN_WRITE,
                target1 != NONE,
                fs.is_file(target1),
                sem.permits(fs, t, Access.WRITE_DATA, lookup1, kind=NodeKind.FILE),
                *[fs.dirty[t + 1][n] == z3.Or(fs.dirty[t][n], inode1 == n) for n in range(N)],
                *fs.frame_except(t, keep=["dirty"]),
            )
        )

        # ---- CREATE_FILE ----------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.CREATE_FILE,
                occ1 == NONE,
                par1 != NONE,
                fs.is_dir(par1),
                fs.node_in(slot, fs.free_file_nodes),
                slot_free,
                sem.permits(fs, t, Access.WRITE_CREATE, a1, kind=NodeKind.FILE),
                *creation_effects(par1, name1, canon1),
            )
        )

        # ---- MKDIR ------------------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.MKDIR,
                occ1 == NONE,
                par1 != NONE,
                fs.is_dir(par1),
                fs.node_in(slot, fs.free_dir_nodes),
                slot_free,
                sem.permits(fs, t, Access.WRITE_CREATE, a1, kind=NodeKind.DIR),
                *creation_effects(par1, name1, canon1),
            )
        )

        # ---- SYMLINK ----------------------------------------------------------
        if fs.symlink_nodes:
            clauses.append(
                z3.And(
                    sv.op == Op.SYMLINK,
                    occ1 == NONE,
                    par1 != NONE,
                    fs.is_dir(par1),
                    fs.node_in(slot, fs.symlink_nodes),
                    slot_free,
                    a2 != a1,
                    sem.permits(fs, t, Access.WRITE_CREATE, a1, kind=NodeKind.SYMLINK),
                    *creation_effects(par1, name1, canon1, sym_target_expr=a2),
                )
            )

        # ---- LINK -------------------------------------------------------------
        if fs.hardlink_nodes:
            clauses.append(
                z3.And(
                    sv.op == Op.LINK,
                    occ1 == NONE,
                    par1 != NONE,
                    fs.is_dir(par1),
                    target2 != NONE,
                    fs.is_file(target2),
                    fs.node_in(slot, fs.hardlink_nodes),
                    slot_free,
                    sem.permits(fs, t, Access.WRITE_CREATE, a1, kind=NodeKind.FILE),
                    # Landlock checks REFER on both parents for a cross-directory link.
                    sem.rename_feasible(fs, t, a2, a1),
                    sem.rename_permitted(fs, t, a2, a1),
                    (z3.BoolVal(True) if is_landlock(sem)
                     else sem.permits(fs, t, Access.WRITE_DATA, a2, kind=NodeKind.FILE)),
                    *creation_effects(par1, name1, canon1,
                                      link_target_expr=fs.deref_inode(t, target2)),
                )
            )

        # ---- UNLINK -------------------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.UNLINK,
                occ1 != NONE,
                z3.Implies(fs.is_dir(occ1), fs.has_no_children(t, occ1)),
                sem.permits_entry(fs, t, Access.WRITE_UNLINK, a1, occ1),
                *[fs.exists[t + 1][n] == z3.And(fs.exists[t][n], occ1 != n) for n in range(N)],
                *[
                    fs.parent[t + 1][n] == z3.If(occ1 == n, z3.IntVal(NONE), fs.parent[t][n])
                    for n in range(N)
                ],
                *fs.frame_except(t, keep=["exists", "parent"]),
            )
        )

        # ---- RENAME ---------------------------------------------------------------
        clauses.append(
            z3.And(
                sv.op == Op.RENAME,
                occ1 != NONE,
                occ1 != 0,
                par2 != NONE,
                fs.is_dir(par2),
                # Only effective renames are transitions. Two names for one
                # inode are a POSIX no-op. Replacement also removes the old dst.
                fs.deref_inode(t, occ1) != fs.deref_inode(t, occ2),
                z3.Implies(occ2 != NONE, z3.And(
                    fs.is_dir(occ1) == fs.is_dir(occ2),
                    z3.Implies(fs.is_dir(occ2), fs.has_no_children(t, occ2)),
                    sem.permits_entry(fs, t, Access.WRITE_UNLINK, a2, occ2),
                )),
                sem.permits_entry(fs, t, Access.WRITE_UNLINK, a1, occ1),
                sem.permits_entry(fs, t, Access.WRITE_CREATE, a2, occ1),
                sem.rename_feasible(fs, t, a1, a2),
                sem.rename_permitted(fs, t, a1, a2),
                *[
                    fs.exists[t + 1][n] == z3.And(fs.exists[t][n], occ2 != n)
                    for n in range(N)
                ],
                *[
                    fs.parent[t + 1][n] == z3.If(
                        occ1 == n, par2, z3.If(occ2 == n, NONE, fs.parent[t][n])
                    )
                    for n in range(N)
                ],
                *[
                    fs.nameid[t + 1][n] == z3.If(occ1 == n, name2, fs.nameid[t][n])
                    for n in range(N)
                ],
                *fs.frame_except(t, keep=["exists", "parent", "nameid"]),
            )
        )

        # ---- FCNTL_OP ---------------------------------------------------------------
        allowed_pairs = [
            z3.And(a1 == p, sv.cmd == ci)
            for p in range(len(u))
            for ci, cmd in enumerate(cmds)
            if sem.permits_fcntl(u.paths[p], cmd)
        ]
        clauses.append(
            z3.And(
                sv.op == Op.FCNTL_OP,
                occ1 != NONE,
                z3.Or(allowed_pairs) if allowed_pairs else z3.BoolVal(False),
                *fs.frame_all(t),
            )
        )

        return z3.Or(clauses)

    # -- goals -----------------------------------------------------------------
    def policy_observations(self, fs, t, sv) -> list[Observation]:
        """Observe canonical bindings as well as the original data resource."""
        u = fs.paths
        reads = [p for p, s in enumerate(u.paths) if self.policy.read_denied(s)]
        writes = [p for p, s in enumerate(u.paths) if self.policy.write_denied(s)]
        out = []

        def observe(guard, target, denied):
            if denied:
                out.append(Observation(z3.And(guard, fs.select_in(target, denied)), target, t + 1))

        inode = fs.deref_inode(t, fs.resolve(t, sv.arg1))
        origin = fs.select_node_field(inode, fs.canon[t])
        lookup = fs.select_static(fs.canonical_lookup_path(t, sv.arg1), u.canon_idx)
        for target in (origin, lookup):
            observe(sv.op == Op.OPEN_READ, target, reads)
            observe(sv.op == Op.OPEN_WRITE, target, writes)

        # RENAME removes the source binding and installs a new destination
        # binding, including when the destination already had an occupant.
        observe(sv.op == Op.RENAME, fs.select_static(sv.arg2, u.canon_idx), writes)
        replaced = fs.select_occ(t, sv.arg2)
        observe(sv.op == Op.RENAME, fs.select_node_field(replaced, fs.canon[t]), writes)
        removes = z3.Or(sv.op == Op.UNLINK, sv.op == Op.RENAME)
        creates = z3.Or(sv.op == Op.CREATE_FILE, sv.op == Op.MKDIR,
                        sv.op == Op.SYMLINK, sv.op == Op.LINK)
        observe(z3.Or(removes, creates), fs.select_static(sv.arg1, u.canon_idx), writes)
        entry = fs.select_occ(t, sv.arg1)
        observe(removes, fs.select_node_field(entry, fs.canon[t]), writes)
        return out

    def policy_violation(self, fs: SymbolicFilesystem, t: int, sv: StepVars) -> z3.BoolRef:
        return z3.Or([obs.condition for obs in self.policy_observations(fs, t, sv)])

    def canonical_observations(self, fs, k) -> list[Observation]:
        """Present final bindings whose inode changed or whose data may have changed."""
        targets = self.policy.protected_canonical_paths
        if not targets:
            raise ValueError("P3 requires at least one protected canonical target")
        out = []
        for path in targets:
            p = fs.paths.index.get(normalize_path(path))
            if not path or p not in fs.paths.declared:
                raise ValueError(f"P3 canonical target {path!r} not declared in world")
            occ = fs.occ(k, p)
            inode = fs.deref_inode(k, occ)
            initial = fs.deref_inode(0, fs.occ(0, p))
            changed = z3.Or(inode != initial, fs.select_node_bool(inode, fs.dirty[k]))
            out.append(Observation(z3.And(occ != NONE, changed), p))
        return out

    def canonical_closure_breach(self, fs: SymbolicFilesystem, k: int) -> z3.BoolRef:
        return z3.Or([obs.condition for obs in self.canonical_observations(fs, k)])

    # -- search ------------------------------------------------------------------
    def search(
        self,
        property_name: str,
        goal,
        max_k: int,
        *,
        min_k: int = 1,
        extra=None,
        prefer=None,
    ) -> BMCResult:
        """Check each depth in the inclusive interval until SAT or UNKNOWN.

        *goal* returns a Boolean or a list of path observations to disjoin.
        With ``min_k=0``, the first solve checks the initial state with no
        transitions. Both ``goal`` and ``extra`` then receive an empty step list.
        Optional ``prefer(fs, steps, k)`` breaks ties between satisfying models
        at the same depth. It cannot change the verdict or the search bound.
        """
        if not 0 <= min_k <= max_k:
            raise ValueError(f"expected 0 <= min_k <= max_k, got min_k={min_k}, max_k={max_k}")

        total = 0.0
        per_k: dict[int, float] = {}
        for k in range(min_k, max_k + 1):
            solver, fs, steps, sem = self.build(k)
            query = goal(fs, steps, k)
            observations = query if isinstance(query, list) else None
            if observations is not None:
                query = z3.Or([obs.condition for obs in observations])
            if isinstance(query, bool):
                query = z3.BoolVal(query)
            solver.add(query)
            if extra is not None:
                solver.add(extra(fs, steps, k))
            t0 = time.perf_counter()
            verdict = solver.check()
            model = solver.model() if verdict == z3.sat else None
            if model is not None and prefer is not None:
                preference = prefer(fs, steps, k)
                # Keep the original witness if the preference is UNSAT or UNKNOWN.
                if not z3.is_true(model.eval(preference)) and solver.check(preference) == z3.sat:
                    model = solver.model()
            elapsed = (time.perf_counter() - t0) * 1000.0
            per_k[k] = elapsed
            total += elapsed
            if model is not None:
                if not z3.is_true(model.eval(query, model_completion=True)):
                    raise ValueError("solver model does not satisfy the witness goal")
                witness = self._extract(property_name, model, fs, steps, sem, k, total,
                                        observations)
                return BMCResult(
                    property_name=property_name,
                    status="sat",
                    max_k=max_k,
                    solve_time_ms=total,
                    backend=self.ir.backend,
                    profile=self.ir.name,
                    witness=witness,
                    per_k_ms=per_k,
                )
            if verdict == z3.unknown:
                return BMCResult(
                    property_name=property_name,
                    status="unknown",
                    max_k=max_k,
                    solve_time_ms=total,
                    backend=self.ir.backend,
                    profile=self.ir.name,
                    detail=solver.reason_unknown(),
                    per_k_ms=per_k,
                )
        return BMCResult(
            property_name=property_name,
            status="unsat",
            max_k=max_k,
            solve_time_ms=total,
            backend=self.ir.backend,
            profile=self.ir.name,
            detail=f"no counter-example within k<={max_k}",
            per_k_ms=per_k,
        )

    # -- witness extraction ---------------------------------------------------------
    def _extract(
        self,
        property_name: str,
        model: z3.ModelRef,
        fs: SymbolicFilesystem,
        steps: list[StepVars],
        sem: BackendSemantics,
        k: int,
        total_ms: float,
        observations: list[Observation] | None = None,
    ) -> WitnessTrace:
        u = fs.paths
        cmds = self._fcntl_override or sem.fcntl_commands() or (0,)

        def ival(expr) -> int:
            return model.eval(expr, model_completion=True).as_long()

        trace = WitnessTrace(
            property_name=property_name,
            backend=self.ir.backend,
            profile=self.ir.name,
            k=k,
            solve_time_ms=total_ms,
            world=self.world.name,
            initial_state=fs.describe_state(model, 0),
            final_state=fs.describe_state(model, k),
        )

        # Generic pinned traces can also carry a P1 event. Never infer a hit
        # from the ordering of the protected names or from an unrelated denial.
        explicit = observations is not None
        if observations is None:
            observations = [obs for t, sv in enumerate(steps)
                            for obs in self.policy_observations(fs, t, sv)]
        for obs in observations:
            if z3.is_true(model.eval(obs.condition, model_completion=True)):
                target = obs.target if isinstance(obs.target, int) else ival(obs.target)
                if not 0 <= target < len(u):
                    raise ValueError("witness observation has no valid path")
                trace.target_path = u.paths[target]
                trace.hit_step = obs.step
                break
        else:
            if explicit:
                raise ValueError("solver model has no matching witness observation")

        for t, sv in enumerate(steps):
            op = ival(sv.op)
            p1 = ival(sv.arg1)
            p2 = ival(sv.arg2)
            name = OP_NAMES[op]
            path = u.paths[p1]
            arg: str | None = None
            inode: int | None = None
            permitted = ""
            effect = ""

            cmd = None

            # Data accesses follow the same inode as the OPEN_WRITE dirty bit.
            # Entry operations such as UNLINK and RENAME act on the name itself.
            if op in (Op.OPEN_READ, Op.OPEN_WRITE):
                resource = fs.deref_inode(t, fs.resolve(t, sv.arg1))
            else:
                resource = fs.select_occ(t, sv.arg1)
            node = ival(resource)
            inode = node if node != NONE else None

            if op == Op.NOOP:
                path, inode = "-", None
            elif op == Op.OPEN_READ:
                permitted = self._why(sem, u, model, fs, t, sv, Access.READ_DATA)
                effect = "no state change"
            elif op == Op.OPEN_WRITE:
                permitted = self._why(sem, u, model, fs, t, sv, Access.WRITE_DATA)
                effect = f"marks inode#{node} modified"
            elif op in (Op.CREATE_FILE, Op.MKDIR):
                permitted = self._why(sem, u, model, fs, t, sv, Access.WRITE_CREATE, raw=True)
                effect = f"new inode#{ival(sv.slot)} born at {path}"
                inode = ival(sv.slot)
            elif op == Op.SYMLINK:
                arg = u.paths[p2]
                permitted = self._why(sem, u, model, fs, t, sv, Access.WRITE_CREATE, raw=True)
                effect = f"symlink inode#{ival(sv.slot)} -> {arg}"
                inode = ival(sv.slot)
            elif op == Op.LINK:
                arg = u.paths[p2]
                permitted = self._why(sem, u, model, fs, t, sv, Access.WRITE_CREATE, raw=True)
                linked = ival(fs.deref_inode(t, fs.resolve(t, sv.arg2)))
                effect = f"hard link inode#{ival(sv.slot)} aliases inode#{linked}"
                inode = ival(sv.slot)
            elif op == Op.UNLINK:
                permitted = self._why(sem, u, model, fs, t, sv, Access.WRITE_UNLINK, raw=True)
                effect = f"unlinks inode#{node}"
            elif op == Op.RENAME:
                arg = u.paths[p2]
                why_src = self._why(sem, u, model, fs, t, sv, Access.WRITE_UNLINK, raw=True)
                why_dst = self._why(sem, u, model, fs, t, sv, Access.WRITE_CREATE,
                                    raw=True, destination=True)
                permitted = f"unlink({path}): {why_src} | create({arg}): {why_dst}"
                if ival(fs.select_occ(t, sv.arg2)) != NONE:
                    why_old = self._why(sem, u, model, fs, t, sv, Access.WRITE_UNLINK,
                                        raw=True, destination=True)
                    permitted += f" | replace({arg}): {why_old}"
                extra = sem.rename_explanation(path, arg)
                effect = f"relocates inode#{node} to {arg}" + (f"; {extra}" if extra else "")
            elif op == Op.FCNTL_OP:
                cmd = cmds[ival(sv.cmd)]
                arg = f"cmd={cmd}"
                permitted = f"system-fcntl command {cmd} permitted"
                effect = "no state change"

            step = WitnessStep(t + 1, name, path, arg, inode, permitted, effect, cmd)
            self._validate_step(model, fs, t, sv, step, cmds)
            trace.steps.append(step)

        if trace.target_path:
            self._validate_observation(model, fs, observations, trace)
        if trace.hit_step is not None:
            trace.violated_rule = trace.steps[trace.hit_step - 1].permitted_by
        return trace

    @staticmethod
    def _validate_observation(model, fs, observations, trace):
        """Replay the reported target and hit step against the goal disjuncts."""
        target = fs.paths.index.get(trace.target_path)
        if target is None or (trace.hit_step is not None and not 1 <= trace.hit_step <= trace.k):
            raise ValueError("invalid witness target or hit step")
        replay = z3.Or([z3.And(obs.condition, obs.target == target)
                        for obs in observations if obs.step == trace.hit_step])
        if not z3.is_true(model.eval(replay, model_completion=True)):
            raise ValueError("witness target or hit step disagrees with solver model")

    @staticmethod
    def _validate_step(model, fs, t, sv, step, cmds):
        """Re-encode the rendered operands and resource against the same model."""
        op = next((code for code, name in OP_NAMES.items() if name == step.operation), None)
        if step.index != t + 1 or op is None:
            raise ValueError("invalid witness step index or operation")
        checks = [sv.op == op]
        if op != Op.FCNTL_OP and step.command_id is not None:
            raise ValueError("unexpected witness command")
        if op == Op.NOOP:
            if step.path != "-" or step.inode is not None:
                raise ValueError("unexpected NOOP resource")
        else:
            if step.path not in fs.paths.index or step.inode not in range(fs.num_nodes):
                raise ValueError("invalid witness path or inode")
            checks.append(sv.arg1 == fs.paths.idx(step.path))
            if op in (Op.CREATE_FILE, Op.MKDIR, Op.SYMLINK, Op.LINK):
                checks.extend((sv.slot == step.inode, fs.select_occ(t + 1, sv.arg1) == step.inode))
            elif op in (Op.OPEN_READ, Op.OPEN_WRITE):
                checks.append(fs.deref_inode(t, fs.resolve(t, sv.arg1)) == step.inode)
            else:
                checks.append(fs.select_occ(t, sv.arg1) == step.inode)
        if op in (Op.RENAME, Op.SYMLINK, Op.LINK):
            if step.argument not in fs.paths.index:
                raise ValueError("invalid witness second path")
            checks.append(sv.arg2 == fs.paths.idx(step.argument))
            if op == Op.RENAME:
                checks.append(fs.select_occ(t + 1, sv.arg2) == step.inode)
            elif op == Op.SYMLINK:
                checks.append(fs.sym_target[t + 1][step.inode] == sv.arg2)
            else:
                checks.append(fs.link_target[t + 1][step.inode] ==
                              fs.deref_inode(t, fs.resolve(t, sv.arg2)))
        elif op == Op.FCNTL_OP:
            checks.append(z3.Or([sv.cmd == i for i, cmd in enumerate(cmds)
                                 if cmd == step.command_id and step.argument == f"cmd={cmd}"]))
        elif step.argument is not None:
            raise ValueError("unexpected witness argument")
        if not z3.is_true(model.eval(z3.And(checks), model_completion=True)):
            raise ValueError(f"witness step {t + 1} disagrees with solver model")

    @staticmethod
    def _why(
        sem: BackendSemantics,
        u,
        model: z3.ModelRef,
        fs: SymbolicFilesystem,
        t: int,
        sv: StepVars,
        access: str,
        *,
        raw: bool = False,
        destination: bool = False,
    ) -> str:
        operand = sv.arg2 if destination else sv.arg1
        expr = operand if raw else fs.canonical_lookup_path(t, operand)
        idx = model.eval(expr, model_completion=True).as_long()
        path = u.paths[idx]
        if access == Access.WRITE_CREATE:
            node = fs.occ(t + 1, idx)
        elif access == Access.WRITE_UNLINK:
            node = fs.occ(t, idx)
        else:
            node = fs.resolve(t, idx)
        kind = fs.kinds[model.eval(node, model_completion=True).as_long()]
        if isinstance(sem, LandlockSemantics):
            ok, why = sem.explain_at(fs, t, model, path, access, kind)
        else:
            ok, why = sem.explain(path, access, kind=kind)
        if not ok:
            raise ValueError(f"witness permission disagrees with model at step {t + 1}")
        return why


def is_landlock(sem: BackendSemantics) -> bool:
    return isinstance(sem, LandlockSemantics)
