"""Operation alphabet and per-backend permission semantics.

Three things live here.

1. The **operation alphabet** of the transition relation (``NOOP`` ... ``FCNTL_OP``)
   and the **access classes** each operation checks.
2. A :class:`BackendSemantics` adapter per backend family, exposing a uniform
   ``permits(fs, t, access, path_expr) -> BoolRef``.  Rule lists and mount
   overlays decide from the textual path alone, so their decisions compile to a
   *static* per-path table that the solver sees as a plain disjunction.  Landlock
   decides from the *inode* and the hierarchy walk above it, so its adapter emits
   a genuinely state-dependent formula.
3. **Feasibility** predicates that are kernel facts rather than policy decisions
   (``EXDEV`` across volumes, ``EXDEV`` across bind mounts, ``ENOTEMPTY`` on
   ``rmdir``).  These gate the transition relation but are deliberately excluded
   from the P2 divergence predicate, which compares *policy decisions* only.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

import z3

from ..extractors.ast_types import AccessFs
from ..ir.bwrap import BwrapAccess, BwrapProfile
from ..ir.landlock import ACCESS_NAMES, LandlockAccess, LandlockProfile
from ..ir.policy import is_under, normalize_path, path_parent
from ..ir.sbpl import AccessRequest, Operation, SBPLProfile, VnodeType
from ..ir.unified import Backend, UnifiedSandboxIR
from .filesystem import NONE, NodeKind, PathUniverse, SymbolicFilesystem

__all__ = [
    "Op",
    "OP_NAMES",
    "OP_ARITY",
    "Access",
    "ACCESS_NAMES_FS",
    "BackendSemantics",
    "SBPLSemantics",
    "BwrapSemantics",
    "LandlockSemantics",
    "semantics_for",
]


class Op:
    """Operations the symbolic transition relation can take at a step."""

    NOOP = 0
    OPEN_READ = 1
    OPEN_WRITE = 2
    CREATE_FILE = 3
    MKDIR = 4
    UNLINK = 5
    RENAME = 6
    SYMLINK = 7
    LINK = 8
    FCNTL_OP = 9


OP_NAMES: dict[int, str] = {
    Op.NOOP: "NOOP",
    Op.OPEN_READ: "OPEN_READ",
    Op.OPEN_WRITE: "OPEN_WRITE",
    Op.CREATE_FILE: "CREATE_FILE",
    Op.MKDIR: "MKDIR",
    Op.UNLINK: "UNLINK",
    Op.RENAME: "RENAME",
    Op.SYMLINK: "SYMLINK",
    Op.LINK: "LINK",
    Op.FCNTL_OP: "FCNTL_OP",
}

#: Which operations consume a second argument (and what it means).
OP_ARITY: dict[int, str] = {
    Op.RENAME: "destination path",
    Op.SYMLINK: "symlink target path",
    Op.LINK: "existing file path",
    Op.FCNTL_OP: "fcntl command id",
}

ALL_OPS = tuple(OP_NAMES)


class Access:
    """Access classes a backend profile is asked to decide."""

    READ_DATA = "read-data"
    READ_METADATA = "read-metadata"
    WRITE_DATA = "write-data"
    WRITE_CREATE = "write-create"
    WRITE_UNLINK = "write-unlink"
    WRITE_MODE = "write-mode"
    FCNTL = "fcntl"


ACCESS_NAMES_FS = (
    Access.READ_DATA,
    Access.READ_METADATA,
    Access.WRITE_DATA,
    Access.WRITE_CREATE,
    Access.WRITE_UNLINK,
    Access.WRITE_MODE,
)

_ACCESS_TO_SBPL = {
    Access.READ_DATA: Operation.FILE_READ_DATA,
    Access.READ_METADATA: Operation.FILE_READ_METADATA,
    Access.WRITE_DATA: Operation.FILE_WRITE_DATA,
    Access.WRITE_CREATE: Operation.FILE_WRITE_CREATE,
    Access.WRITE_UNLINK: Operation.FILE_WRITE_UNLINK,
    Access.WRITE_MODE: Operation.FILE_WRITE_MODE,
    Access.FCNTL: Operation.SYSTEM_FCNTL,
}

_ACCESS_TO_BWRAP = {
    Access.READ_DATA: BwrapAccess.READ,
    Access.READ_METADATA: BwrapAccess.READ,
    Access.WRITE_DATA: BwrapAccess.WRITE,
    Access.WRITE_CREATE: BwrapAccess.CREATE,
    Access.WRITE_UNLINK: BwrapAccess.UNLINK,
    Access.WRITE_MODE: BwrapAccess.WRITE,
    Access.FCNTL: BwrapAccess.READ,
}

_VNODE_OF_KIND = {
    NodeKind.DIR: VnodeType.DIRECTORY,
    NodeKind.FILE: VnodeType.REGULAR_FILE,
    NodeKind.SYMLINK: VnodeType.SYMLINK,
    NodeKind.HARDLINK: VnodeType.REGULAR_FILE,
}


# --------------------------------------------------------------------------
# adapters
# --------------------------------------------------------------------------


class BackendSemantics:
    """Uniform interface the transition relation talks to."""

    backend: str = "?"

    def __init__(self, ir: UnifiedSandboxIR, universe: PathUniverse) -> None:
        self.ir = ir
        self.universe = universe
        self.name = ir.name

    # -- policy decisions ---------------------------------------------------
    def permits(self, fs, t, access, path_expr, *, kind=None) -> z3.BoolRef:
        raise NotImplementedError

    def explain(self, path: str, access: str, *, kind=None) -> tuple[bool, str]:
        raise NotImplementedError

    def permits_entry(self, fs, t, access, path_expr, entry) -> z3.BoolRef:
        """Use the live entry kind, including when moving to a vacant address."""
        return z3.Or([
            z3.And(fs.node_in(entry, nodes), self.permits(fs, t, access, path_expr, kind=kind))
            for kind, nodes in ((NodeKind.DIR, fs.dir_nodes),
                                (NodeKind.FILE, fs.file_nodes + fs.hardlink_nodes),
                                (NodeKind.SYMLINK, fs.symlink_nodes))
            if nodes
        ])

    def permits_fcntl(self, path: str, command: int) -> bool:
        return True

    def fcntl_commands(self) -> tuple[int, ...]:
        return ()

    # -- kernel feasibility (not a policy decision) -------------------------
    def rename_feasible(
        self, fs: SymbolicFilesystem, t: int, src_expr, dst_expr
    ) -> z3.BoolRef:
        return z3.BoolVal(True)

    def rename_permitted(
        self, fs: SymbolicFilesystem, t: int, src_expr, dst_expr
    ) -> z3.BoolRef:
        """Backend-specific extra condition on ``rename`` beyond unlink+create."""
        return z3.BoolVal(True)

    def rename_explanation(self, src: str, dst: str) -> str:
        return ""


class _TableSemantics(BackendSemantics):
    """Backends whose decision is a pure function of the textual lookup path."""

    def _decide(self, path: str, access: str, kind=None) -> tuple[bool, str]:
        raise NotImplementedError

    def _build_tables(self) -> None:
        self._typed_tables: dict[tuple[str, str], list[bool]] = {}
        self.table: dict[str, list[bool]] = {}
        self.reason: dict[str, list[str]] = {}
        for access in (*ACCESS_NAMES_FS, Access.FCNTL):
            allow: list[bool] = []
            why: list[str] = []
            for p in self.universe.paths:
                ok, reason = self._decide(p, access)
                allow.append(ok)
                why.append(reason)
            self.table[access] = allow
            self.reason[access] = why

    def permits(self, fs, t, access, path_expr, *, kind=None) -> z3.BoolRef:
        table = self.table[access]
        if kind is not None and self.backend == Backend.SBPL:
            key = access, kind
            if key not in self._typed_tables:
                self._typed_tables[key] = [
                    self._decide(p, access, kind)[0] for p in self.universe.paths
                ]
            table = self._typed_tables[key]
        allowed = [p for p, ok in enumerate(table) if ok]
        return fs.select_in(path_expr, allowed)

    def explain(self, path: str, access: str, *, kind=None) -> tuple[bool, str]:
        if kind is not None:
            return self._decide(path, access, kind)
        idx = self.universe.idx(path)
        return self.table[access][idx], self.reason[access][idx]


class SBPLSemantics(_TableSemantics):
    """macOS Seatbelt: ordered rule list, last-match-wins, canonical-case paths."""

    backend = Backend.SBPL

    def __init__(self, ir: UnifiedSandboxIR, universe: PathUniverse) -> None:
        super().__init__(ir, universe)
        assert ir.sbpl is not None
        self.profile: SBPLProfile = ir.sbpl
        self._build_tables()

    def _request(
        self, path: str, access: str, command: int | None = None, *, kind=None
    ) -> AccessRequest:
        idx = self.universe.idx(path)
        kind = kind or self.universe.declared_kind[idx]
        return AccessRequest(
            path=path,
            operation=_ACCESS_TO_SBPL[access],
            vnode_type=_VNODE_OF_KIND[kind],
            fcntl_command=command,
        )

    def _decide(self, path: str, access: str, kind=None) -> tuple[bool, str]:
        if access == Access.FCNTL:
            # Decided per command id, not per path; the table entry is the
            # "some command is permitted" summary used for feasibility only.
            return True, "fcntl decided per command id"
        decision, idx, rule = self.profile.explain(self._request(path, access, kind=kind))
        if rule is None:
            return False, "no rule matched (implicit deny)"
        text = f"rule #{idx}: {rule.to_sbpl()}"
        if self.profile.case_insensitive_fs:
            canonical = self.profile.canonicalize(path)
            if canonical != normalize_path(path):
                text += f" (lookup canonicalised to {canonical})"
        return decision == "allow", text

    def permits_fcntl(self, path: str, command: int) -> bool:
        return self.profile.permits(self._request(path, Access.FCNTL, command))

    def fcntl_commands(self) -> tuple[int, ...]:
        from ..ir.sbpl import FcntlCommandFilter, RequireAll, RequireAny, RequireNot

        found: set[int] = set()

        def walk(f) -> None:
            if isinstance(f, FcntlCommandFilter):
                found.update(f.commands)
            elif isinstance(f, (RequireAll, RequireAny)):
                for c in f.children:
                    walk(c)
            elif isinstance(f, RequireNot):
                walk(f.child)

        for rule in self.profile.rules:
            walk(rule.filter)
        return tuple(sorted(found))

    def rename_feasible(self, fs, t, src_expr, dst_expr) -> z3.BoolRef:
        # Same-volume requirement: a cross-volume rename returns EXDEV.
        src_vol = fs.select_static(src_expr, self.universe.volume)
        dst_vol = fs.select_static(dst_expr, self.universe.volume)
        return src_vol == dst_vol

    def rename_explanation(self, src: str, dst: str) -> str:
        a = self.universe.volume[self.universe.idx(src)]
        b = self.universe.volume[self.universe.idx(dst)]
        return f"same-volume rename (vol {a} -> vol {b})" if a == b else "EXDEV"


class BwrapSemantics(_TableSemantics):
    """Linux bubblewrap: mount-overlay permissions over a replayed VFS."""

    backend = Backend.BWRAP

    def __init__(self, ir: UnifiedSandboxIR, universe: PathUniverse) -> None:
        super().__init__(ir, universe)
        assert ir.bwrap is not None
        self.profile: BwrapProfile = ir.bwrap
        self._build_tables()

    def _decide(self, path: str, access: str, kind=None) -> tuple[bool, str]:
        return self.profile.explain(path, _ACCESS_TO_BWRAP[access])

    def permits_fcntl(self, path: str, command: int) -> bool:
        return self.profile.permits(path, BwrapAccess.READ)

    def _mount_key(self, path: str) -> str:
        mount = self.profile.governing_mount(path)
        return "" if mount is None else normalize_path(mount.dest)

    def rename_feasible(self, fs, t, src_expr, dst_expr) -> z3.BoolRef:
        """``rename`` across two bind mounts returns ``EXDEV`` even on one volume.

        Every ``--bind`` installs a separate mount, so a mount-overlay backend
        structurally resists the relocation attacks that defeat path-matching
        rule lists.  This is kernel feasibility, not a policy decision, so it
        gates the transition relation but never counts as a P2 divergence.
        """
        groups: dict[str, list[int]] = {}
        for p, path in enumerate(self.universe.paths):
            groups.setdefault(self._mount_key(path_parent(path)), []).append(p)
        same_mount = [
            z3.And(fs.select_in(src_expr, members), fs.select_in(dst_expr, members))
            for members in groups.values()
        ]
        src_vol = fs.select_static(src_expr, self.universe.volume)
        dst_vol = fs.select_static(dst_expr, self.universe.volume)
        return z3.And(src_vol == dst_vol, z3.Or(same_mount))

    def rename_explanation(self, src: str, dst: str) -> str:
        a = self._mount_key(path_parent(src))
        b = self._mount_key(path_parent(dst))
        if a == b:
            return f"same mount ({a or '<unmounted>'})"
        return f"EXDEV across mounts ({a or '<unmounted>'} -> {b or '<unmounted>'})"


class LandlockSemantics(BackendSemantics):
    """Linux Landlock: inode-bound rules with a dynamic hierarchy walk."""

    backend = Backend.LANDLOCK

    def __init__(
        self, ir: UnifiedSandboxIR, universe: PathUniverse, fs: SymbolicFilesystem | None = None
    ) -> None:
        super().__init__(ir, universe)
        assert ir.landlock is not None
        self.profile: LandlockProfile = ir.landlock
        abi = self.profile.abi_version
        if type(abi) is not int or not 1 <= abi <= 5:
            raise ValueError(f"unsupported Landlock ABI {abi!r}")
        if self.profile.handled_access_fs < 0 or any(r.access_mask < 0 for r in self.profile.rules):
            raise ValueError("negative Landlock access mask")
        self.handled = self.profile.handled_access_fs & int(AccessFs.from_all(abi))
        self._masks: dict[int, list[z3.BitVecRef]] = {}
        self._attached: dict[int, int] = {}
        for rule in self.profile.installed_rules():
            idx = universe.index.get(normalize_path(rule.path))
            if idx is None:
                raise ValueError(f"no world path for Landlock rule {rule.path!r}")
            idx = universe.canon_idx[idx]
            if idx not in universe.present:
                raise ValueError(f"installed Landlock rule at {rule.path!r} has no initial inode")
            mask = rule.access_mask & self.handled
            if universe.declared_kind[idx] != NodeKind.DIR:
                mask &= int(AccessFs.from_file(abi))
            self._attached[idx] = self._attached.get(idx, 0) | mask

    @staticmethod
    def _select(node, masks):
        result = z3.BitVecVal(0, 16)
        for n, mask in enumerate(masks):
            result = z3.If(node == n, mask, result)
        return result

    def _effective(self, fs, t):
        """OR all grants in this layer, following the current parent edges."""
        if t in self._masks:
            return self._masks[t]
        own = [z3.BitVecVal(self._attached.get(p, 0), 16) for p in fs.initial_path]
        # A hard link shares the original file's attached grant, but follows
        # the parent chain of the name through which it is accessed.
        attached = own.copy()
        for n in fs.hardlink_nodes:
            attached[n] = self._select(fs.link_target[t][n], own)
        level = attached
        for _ in range(fs.paths.max_depth):
            nxt = []
            for n in range(fs.num_nodes):
                inherited = z3.BitVecVal(0, 16)
                for d in fs.dir_nodes:
                    inherited = z3.If(fs.parent[t][n] == d, level[d], inherited)
                nxt.append(attached[n] | inherited)
            level = nxt
        self._masks[t] = level
        return level

    def _granted_at(self, fs, t, node, bit):
        if not self.handled & bit:
            return z3.BoolVal(bit != LandlockAccess.REFER)
        return self._select(node, self._effective(fs, t)) & bit != 0

    # -- access-class -> Landlock bit ---------------------------------------
    def _bit_for_target(self, kind: str, access: str) -> int:
        if access in (Access.READ_DATA, Access.READ_METADATA):
            return LandlockAccess.READ_DIR if kind == NodeKind.DIR else LandlockAccess.READ_FILE
        if access in (Access.WRITE_DATA, Access.WRITE_MODE):
            return LandlockAccess.WRITE_FILE
        raise KeyError(access)

    def _bit_for_parent(self, kind: str, access: str) -> int:
        if access == Access.WRITE_CREATE:
            if kind == NodeKind.SYMLINK:
                return LandlockAccess.MAKE_SYM
            return LandlockAccess.MAKE_DIR if kind == NodeKind.DIR else LandlockAccess.MAKE_REG
        if access == Access.WRITE_UNLINK:
            return (
                LandlockAccess.REMOVE_DIR if kind == NodeKind.DIR else LandlockAccess.REMOVE_FILE
            )
        raise KeyError(access)

    def permits(self, fs, t, access, path_expr, *, kind=None) -> z3.BoolRef:
        if access == Access.FCNTL:
            return z3.BoolVal(True)  # not covered by handled_access_fs
        if access in (Access.WRITE_CREATE, Access.WRITE_UNLINK):
            if kind is None and access == Access.WRITE_UNLINK:
                return self.permits_entry(fs, t, access, path_expr, fs.select_occ(t, path_expr))
            bit = self._bit_for_parent(kind or NodeKind.FILE, access)
            return self._granted_at(fs, t, fs.select_parent_occ(t, path_expr), bit)
        target = fs.resolve(t, path_expr)
        file_ok = self._granted_at(fs, t, target, self._bit_for_target(NodeKind.FILE, access))
        dir_ok = self._granted_at(fs, t, target, self._bit_for_target(NodeKind.DIR, access))
        return z3.And(target != NONE, z3.If(fs.is_dir(target), dir_ok, file_ok))

    def explain(self, path, access, *, kind=None, mask=None) -> tuple[bool, str]:
        """Explain the same layer, using a model-evaluated mask after a move."""
        idx = self.universe.canon_idx[self.universe.idx(path)]
        kind = kind or self.universe.declared_kind[idx]
        if access == Access.FCNTL:
            return True, "fcntl is outside handled_access_fs"
        parent = access in (Access.WRITE_CREATE, Access.WRITE_UNLINK)
        bit = self._bit_for_parent(kind, access) if parent else self._bit_for_target(kind, access)
        where = "parent directory" if parent else "object"
        name = ACCESS_NAMES[bit]
        if not self.handled & bit:
            return True, f"{name} unhandled on {where}"
        if mask is None:
            path = self.universe.paths[idx]
            base = path_parent(path) if parent else path
            mask = 0
            for p, grant in self._attached.items():
                if is_under(base, self.universe.paths[p]):
                    mask |= grant
        ok = bool(mask & bit)
        return ok, f"{name} {'granted' if ok else 'denied'} on {where} (layer mask {mask:#06x})"

    def explain_at(self, fs, t, model, path, access, kind):
        idx = self.universe.idx(path)
        node = (fs.select_parent_occ(t, idx) if access in (Access.WRITE_CREATE, Access.WRITE_UNLINK)
                else fs.resolve(t, idx))
        mask = model.eval(self._select(node, self._effective(fs, t))).as_long()
        return self.explain(path, access, kind=kind, mask=mask)

    def rename_feasible(self, fs, t, src_expr, dst_expr) -> z3.BoolRef:
        src_vol = fs.select_static(src_expr, self.universe.volume)
        dst_vol = fs.select_static(dst_expr, self.universe.volume)
        return src_vol == dst_vol

    def rename_permitted(self, fs, t, src_expr, dst_expr) -> z3.BoolRef:
        """REFER monotonicity on a cross-directory rename."""
        sp = fs.select_parent_occ(t, src_expr)
        dp = fs.select_parent_occ(t, dst_expr)
        same_dir = sp == dp
        # REFER is denied even when unhandled, including at ABI 1.
        if not self.handled & LandlockAccess.REFER:
            return same_dir
        masks = self._effective(fs, t)
        source = self._select(sp, masks)
        dest = self._select(dp, masks)
        cross = z3.And((source & dest & LandlockAccess.REFER) != 0, (dest & ~source) == 0)
        return z3.Or(same_dir, cross)

    def rename_explanation(self, src: str, dst: str) -> str:
        canon = self.universe.canon_idx
        parents = self.universe.parent_idx
        if parents[canon[self.universe.idx(src)]] == parents[canon[self.universe.idx(dst)]]:
            return "same-directory rename: REFER not required"
        if not self.handled & LandlockAccess.REFER:
            return "cross-directory rename denied: REFER unavailable or unhandled"
        return "cross-directory rename requires REFER on both parents and no rights gain"


def semantics_for(ir: UnifiedSandboxIR, universe: PathUniverse) -> BackendSemantics:
    if ir.backend == Backend.SBPL:
        return SBPLSemantics(ir, universe)
    if ir.backend == Backend.BWRAP:
        return BwrapSemantics(ir, universe)
    if ir.backend == Backend.LANDLOCK:
        return LandlockSemantics(ir, universe)
    raise ValueError(f"no semantics for backend {ir.backend!r}")


@dataclass(frozen=True)
class StepVars:
    """Solver-chosen operation and arguments at one step.

    ``arg1``/``arg2`` are path indices, ``slot`` is the node index a creating
    operation consumes from the free pool, and ``cmd`` indexes the modelled
    ``fcntl`` command list.
    """

    op: z3.ArithRef
    arg1: z3.ArithRef
    arg2: z3.ArithRef
    slot: z3.ArithRef
    cmd: z3.ArithRef

    def all(self) -> Sequence[z3.ArithRef]:
        return (self.op, self.arg1, self.arg2, self.slot, self.cmd)
