"""Symbolic POSIX filesystem state over Z3.

The model is a *finite node universe* -- directories, regular files, symlinks,
hard links and a pool of absent/uncreated slots -- together with a mutable tree
structure encoded as parent pointers and edge names.  Paths are **not** state:
they are a static index over the canonical path strings a benchmark declares,
and a lookup path is resolved against the *current* tree at step ``t``.

That separation is the whole point.  A rule list or mount overlay decides an
access from the textual lookup path, while the resource identity that the
declarative policy talks about rides with the inode.  Relocating a directory
changes which textual path reaches an inode without changing the inode, so the
two disagree -- and the solver can discover that on its own.

State variables, for ``t = 0 .. k``:

=====================  ==========================================================
``exists[t][n]``       node ``n`` is linked into the tree
``parent[t][n]``       node index of ``n``'s parent directory (``-1`` for ``/``)
``nameid[t][n]``       id of the edge name from the parent to ``n``
``depth[t][n]``        distance from ``/`` (bounds the tree and forbids cycles)
``dirty[t][n]``        ``n`` was created or had its data written during the trace
``canon[t][n]``        path index at which ``n`` was *born* -- its resource identity
``sym_target[t][s]``   path index a symlink node points at
``link_target[t][h]``  node index a hard link node points at
=====================  ==========================================================
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Sequence

import z3

from ..ir.policy import (
    is_under,
    normalize_path,
    path_ancestors,
    path_basename,
    path_depth,
    path_parent,
)

__all__ = [
    "NodeKind",
    "NodeSpec",
    "WorldSpec",
    "PathUniverse",
    "SymbolicFilesystem",
    "NONE",
]

#: Sentinel for "no node" / "no path".
NONE = -1


class NodeKind:
    DIR = "dir"
    FILE = "file"
    SYMLINK = "symlink"
    HARDLINK = "hardlink"


# --------------------------------------------------------------------------
# world declaration
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class NodeSpec:
    """A node present in the initial filesystem ``F0``."""

    path: str
    kind: str = NodeKind.FILE


def required_parents(paths: Iterable[str], absent_paths: Iterable[str]) -> set[str]:
    """Directories required by initially present nodes, including the root."""
    absent = {normalize_path(p) for p in absent_paths}
    if "/" in absent:
        raise ValueError("explicitly absent ancestor '/' conflicts with the filesystem root")
    parents = {"/"}
    for path in paths:
        if not path.startswith("/"):
            raise ValueError(f"expected an absolute initial path, got {path!r}")
        for parent in path_ancestors(path):
            if parent in absent:
                raise ValueError(f"explicitly absent ancestor {parent!r} required by {path!r}")
            parents.add(parent)
    return parents


@dataclass(frozen=True)
class WorldSpec:
    """Finite abstraction of the filesystem region a benchmark reasons about.

    Only the declared paths exist as *addresses*; the solver may move nodes
    between them but cannot invent new addresses.  Every address an attack needs
    (notably the staging paths a relocated subtree would occupy) must therefore
    be declared -- which also makes each benchmark's search space auditable.
    """

    name: str
    initial: tuple[NodeSpec, ...]
    #: Extra addresses with no occupant at ``F0`` (creation / rename targets).
    absent_paths: tuple[str, ...] = ()
    #: ``prefix -> volume id``; a ``rename`` across volumes fails with ``EXDEV``.
    volumes: tuple[tuple[str, int], ...] = ()
    free_file_slots: int = 1
    free_dir_slots: int = 0
    symlink_slots: int = 0
    hardlink_slots: int = 0
    #: ``alias path -> canonical path`` for case-insensitive volumes.
    aliases: tuple[tuple[str, str], ...] = ()
    max_depth_slack: int = 1

    def validate(self) -> None:
        """Check declarations before normalization can merge distinct bindings."""
        def absolute(path: str) -> str:
            if (not path.startswith("/") or "\0" in path
                    or any(part in (".", "..") for part in path.split("/"))):
                raise ValueError(f"invalid absolute world path {path!r}")
            return normalize_path(path)

        for name in ("free_file_slots", "free_dir_slots", "symlink_slots",
                     "hardlink_slots", "max_depth_slack"):
            count = getattr(self, name)
            if type(count) is not int or count < 0:
                raise ValueError(f"{name} must be a nonnegative integer")

        present = {}
        for node in self.initial:
            path = absolute(node.path)
            if path in present:
                raise ValueError(f"duplicate initial path {path!r}")
            # NodeSpec has no target field. Only trace-created links have targets.
            if node.kind not in (NodeKind.FILE, NodeKind.DIR):
                raise ValueError(f"unsupported initial kind {node.kind!r} at {path!r}")
            present[path] = node.kind
        present.setdefault("/", NodeKind.DIR)

        absent = set()
        for name in self.absent_paths:
            path = absolute(name)
            if path in present or path in absent:
                raise ValueError(f"duplicate or conflicting absent path {path!r}")
            absent.add(path)
        for parent in sorted(required_parents(present, absent)):
            if present.get(parent) != NodeKind.DIR:
                raise ValueError(f"required parent {parent!r} is not a present directory")

        declared = present.keys() | absent
        aliases = set()
        for name, target in self.aliases:
            alias, canonical = absolute(name), absolute(target)
            if alias in declared or alias in aliases or canonical not in declared:
                raise ValueError(f"invalid or duplicate alias {alias!r} -> {canonical!r}")
            aliases.add(alias)
        for path in declared:
            if aliases.intersection(path_ancestors(path)):
                raise ValueError(f"canonical path {path!r} has an alias ancestor")

        volumes = set()
        for prefix, volume in self.volumes:
            prefix = absolute(prefix)
            if prefix in volumes or type(volume) is not int or volume < 0:
                raise ValueError(f"invalid or duplicate volume prefix {prefix!r}")
            volumes.add(prefix)

    def all_declared_paths(self) -> list[str]:
        out = [n.path for n in self.initial] + list(self.absent_paths)
        out += [a for a, _ in self.aliases]
        return out


# --------------------------------------------------------------------------
# static path index
# --------------------------------------------------------------------------


class PathUniverse:
    """Static index over the canonical path strings of a :class:`WorldSpec`."""

    def __init__(self, world: WorldSpec) -> None:
        world.validate()
        alias_map = {normalize_path(a): normalize_path(c) for a, c in world.aliases}

        raw: set[str] = {"/"}
        for p in world.all_declared_paths():
            cur = normalize_path(p)
            while True:
                raw.add(cur)
                if cur == "/":
                    break
                cur = path_parent(cur)
        for canonical in alias_map.values():
            cur = canonical
            while True:
                raw.add(cur)
                if cur == "/":
                    break
                cur = path_parent(cur)

        self.paths: list[str] = sorted(raw, key=lambda s: (path_depth(s), s))
        self.index: dict[str, int] = {p: i for i, p in enumerate(self.paths)}
        self.root = self.index["/"]
        self.present = {self.root, *(self.idx(node.path) for node in world.initial)}
        self.declared = self.present | {self.idx(p) for p in world.absent_paths}

        names = sorted({path_basename(p) for p in self.paths})
        self.name_ids: dict[str, int] = {nm: i for i, nm in enumerate(names)}

        self.parent_idx: list[int] = [
            self.index[path_parent(p)] if p != "/" else NONE for p in self.paths
        ]
        self.name_id: list[int] = [self.name_ids[path_basename(p)] for p in self.paths]
        self.depth: list[int] = [path_depth(p) for p in self.paths]

        self.volume: list[int] = []
        for p in self.paths:
            best_vol, best_len = 0, -1
            for prefix, vol in world.volumes:
                prefix = normalize_path(prefix)
                if is_under(p, prefix) and path_depth(prefix) > best_len:
                    best_vol, best_len = vol, path_depth(prefix)
            self.volume.append(best_vol)

        self.canon_idx: list[int] = []
        for p in self.paths:
            target = alias_map.get(p, p)
            self.canon_idx.append(self.index[target])
        self.alias_paths: tuple[int, ...] = tuple(
            i for i, p in enumerate(self.paths) if self.canon_idx[i] != i
        )

        declared: dict[str, str] = {}
        for node in world.initial:
            declared[normalize_path(node.path)] = node.kind
        for p in self.paths:
            declared.setdefault(p, NodeKind.DIR if self._has_children(p, raw) else NodeKind.FILE)
        declared["/"] = NodeKind.DIR
        self.declared_kind: list[str] = [declared[p] for p in self.paths]

        self.max_depth = max(self.depth) + world.max_depth_slack

    @staticmethod
    def _has_children(path: str, raw: Iterable[str]) -> bool:
        prefix = "/" if path == "/" else path + "/"
        return any(q != path and q.startswith(prefix) for q in raw)

    # -- lookups -----------------------------------------------------------
    def __len__(self) -> int:
        return len(self.paths)

    def idx(self, path: str) -> int:
        return self.index[normalize_path(path)]

    def name(self, i: int) -> str:
        return self.paths[i]

    def under(self, root: str) -> tuple[int, ...]:
        return tuple(i for i, p in enumerate(self.paths) if is_under(p, root))

    def describe(self) -> str:
        return ", ".join(f"{i}:{p}" for i, p in enumerate(self.paths))


# --------------------------------------------------------------------------
# symbolic state
# --------------------------------------------------------------------------


@dataclass
class _NodeLayout:
    kinds: list[str] = field(default_factory=list)
    initial_path: list[int] = field(default_factory=list)

    def of_kind(self, kind: str) -> tuple[int, ...]:
        return tuple(i for i, k in enumerate(self.kinds) if k == kind)


class SymbolicFilesystem:
    """Z3 encoding of the filesystem state over steps ``0 .. k``."""

    def __init__(self, world: WorldSpec, steps: int) -> None:
        self.world = world
        self.steps = steps
        if type(steps) is not int or steps < 0:
            raise ValueError("steps must be a nonnegative integer")
        self.paths = PathUniverse(world)

        layout = _NodeLayout()
        layout.kinds.append(NodeKind.DIR)  # node 0 is '/'
        layout.initial_path.append(self.paths.root)

        ordered = sorted(world.initial, key=lambda n: path_depth(n.path))
        for node in ordered:
            p = normalize_path(node.path)
            if p == "/":
                continue
            layout.kinds.append(node.kind)
            layout.initial_path.append(self.paths.idx(p))
        for _ in range(world.free_dir_slots):
            layout.kinds.append(NodeKind.DIR)
            layout.initial_path.append(NONE)
        for _ in range(world.free_file_slots):
            layout.kinds.append(NodeKind.FILE)
            layout.initial_path.append(NONE)
        for _ in range(world.symlink_slots):
            layout.kinds.append(NodeKind.SYMLINK)
            layout.initial_path.append(NONE)
        for _ in range(world.hardlink_slots):
            layout.kinds.append(NodeKind.HARDLINK)
            layout.initial_path.append(NONE)

        self.kinds = layout.kinds
        self.initial_path = layout.initial_path
        self.num_nodes = len(self.kinds)

        self.dir_nodes = layout.of_kind(NodeKind.DIR)
        self.file_nodes = layout.of_kind(NodeKind.FILE)
        self.symlink_nodes = layout.of_kind(NodeKind.SYMLINK)
        self.hardlink_nodes = layout.of_kind(NodeKind.HARDLINK)
        self.free_dir_nodes = tuple(
            n for n in self.dir_nodes if self.initial_path[n] == NONE
        )
        self.free_file_nodes = tuple(
            n for n in self.file_nodes if self.initial_path[n] == NONE
        )

        T = steps + 1
        N = self.num_nodes
        self.exists = [[z3.Bool(f"ex_{t}_{n}") for n in range(N)] for t in range(T)]
        self.parent = [[z3.Int(f"pa_{t}_{n}") for n in range(N)] for t in range(T)]
        self.nameid = [[z3.Int(f"nm_{t}_{n}") for n in range(N)] for t in range(T)]
        self.depth = [[z3.Int(f"dp_{t}_{n}") for n in range(N)] for t in range(T)]
        self.dirty = [[z3.Bool(f"dy_{t}_{n}") for n in range(N)] for t in range(T)]
        self.canon = [[z3.Int(f"cn_{t}_{n}") for n in range(N)] for t in range(T)]
        self.sym_target = [[z3.Int(f"st_{t}_{n}") for n in range(N)] for t in range(T)]
        self.link_target = [[z3.Int(f"lt_{t}_{n}") for n in range(N)] for t in range(T)]

        self._occ_cache: dict[tuple[int, int], z3.ExprRef] = {}

    # -- frames ------------------------------------------------------------
    def state_vars(self, t: int) -> list[list]:
        return [
            self.exists[t],
            self.parent[t],
            self.nameid[t],
            self.depth[t],
            self.dirty[t],
            self.canon[t],
            self.sym_target[t],
            self.link_target[t],
        ]

    def frame_all(self, t: int) -> list[z3.BoolRef]:
        """Every state variable is unchanged between ``t`` and ``t+1``.

        ``depth`` is never framed: it is fully determined by ``parent`` through
        the structural invariant, and leaving it free keeps creation and rename
        effects from having to restate it.
        """
        return self.frame_except(t, keep=())

    def frame_except(self, t: int, keep: Sequence[str]) -> list[z3.BoolRef]:
        """Frame all state families except those named in *keep*."""
        families = {
            "exists": (self.exists[t], self.exists[t + 1]),
            "parent": (self.parent[t], self.parent[t + 1]),
            "nameid": (self.nameid[t], self.nameid[t + 1]),
            "dirty": (self.dirty[t], self.dirty[t + 1]),
            "canon": (self.canon[t], self.canon[t + 1]),
            "sym_target": (self.sym_target[t], self.sym_target[t + 1]),
            "link_target": (self.link_target[t], self.link_target[t + 1]),
        }
        out: list[z3.BoolRef] = []
        for family, (cur, nxt) in families.items():
            if family in keep:
                continue
            for a, b in zip(cur, nxt):
                out.append(b == a)
        return out

    # -- invariants ---------------------------------------------------------
    def structural_invariants(self, t: int) -> list[z3.BoolRef]:
        cons: list[z3.BoolRef] = []
        root_name = self.paths.name_id[self.paths.root]
        cons.append(self.exists[t][0])
        cons.append(self.parent[t][0] == NONE)
        cons.append(self.nameid[t][0] == root_name)
        cons.append(self.depth[t][0] == 0)
        cons.append(self.canon[t][0] == self.paths.root)
        num_names = len(self.paths.name_ids)
        num_paths = len(self.paths)

        for n in range(1, self.num_nodes):
            ex = self.exists[t][n]
            cons.append(z3.Implies(ex, z3.Or([self.parent[t][n] == d for d in self.dir_nodes])))
            cons.append(z3.Implies(z3.Not(ex), self.parent[t][n] == NONE))
            cons.append(self.nameid[t][n] >= 0)
            cons.append(self.nameid[t][n] < num_names)
            cons.append(self.canon[t][n] >= NONE)
            cons.append(self.canon[t][n] < num_paths)
            cons.append(self.depth[t][n] >= 1)
            cons.append(self.depth[t][n] <= self.paths.max_depth)
            cons.append(
                z3.Implies(
                    ex,
                    z3.Or(
                        [
                            z3.And(
                                self.exists[t][d],
                                self.parent[t][n] == d,
                                self.depth[t][n] == self.depth[t][d] + 1,
                            )
                            for d in self.dir_nodes
                        ]
                    ),
                )
            )
        # No two live nodes share a (parent, name) edge.
        for a in range(1, self.num_nodes):
            for b in range(a + 1, self.num_nodes):
                cons.append(
                    z3.Not(
                        z3.And(
                            self.exists[t][a],
                            self.exists[t][b],
                            self.parent[t][a] == self.parent[t][b],
                            self.nameid[t][a] == self.nameid[t][b],
                        )
                    )
                )
        for s in self.symlink_nodes:
            cons.append(self.sym_target[t][s] >= NONE)
            cons.append(self.sym_target[t][s] < num_paths)
        for h in self.hardlink_nodes:
            cons.append(self.link_target[t][h] >= NONE)
            cons.append(self.link_target[t][h] < self.num_nodes)
        return cons

    def initial_state(self) -> list[z3.BoolRef]:
        cons: list[z3.BoolRef] = []
        for n in range(self.num_nodes):
            p = self.initial_path[n]
            if p == NONE:
                cons.append(z3.Not(self.exists[0][n]))
                cons.append(self.canon[0][n] == NONE)
                cons.append(self.nameid[0][n] == 0)
                cons.append(self.depth[0][n] == 1)
                cons.append(self.sym_target[0][n] == NONE)
                cons.append(self.link_target[0][n] == NONE)
            else:
                cons.append(self.exists[0][n])
                cons.append(self.canon[0][n] == p)
                cons.append(self.nameid[0][n] == self.paths.name_id[p])
                cons.append(self.depth[0][n] == self.paths.depth[p])
                cons.append(self.sym_target[0][n] == NONE)
                cons.append(self.link_target[0][n] == NONE)
                if n != 0:
                    parent_path = self.paths.parent_idx[p]
                    parent_node = self._initial_node_at(parent_path)
                    cons.append(self.parent[0][n] == parent_node)
            cons.append(z3.Not(self.dirty[0][n]))
        return cons

    def _initial_node_at(self, path_index: int) -> int:
        for n, p in enumerate(self.initial_path):
            if p == path_index:
                return n
        raise ValueError(
            f"world {self.world.name!r}: no initial node at {self.paths.name(path_index)!r}"
        )

    # -- derived terms -------------------------------------------------------
    def occ(self, t: int, path_index: int) -> z3.ExprRef:
        """Node occupying *path_index* at step ``t`` (``NONE`` when nothing does)."""
        path_index = self.paths.canon_idx[path_index]
        key = (t, path_index)
        if key in self._occ_cache:
            return self._occ_cache[key]
        if path_index == self.paths.root:
            expr: z3.ExprRef = z3.IntVal(0)
        else:
            parent_expr = self.occ(t, self.paths.parent_idx[path_index])
            nm = self.paths.name_id[path_index]
            expr = z3.IntVal(NONE)
            for n in range(1, self.num_nodes):
                expr = z3.If(
                    z3.And(
                        self.exists[t][n],
                        self.parent[t][n] == parent_expr,
                        self.nameid[t][n] == nm,
                    ),
                    z3.IntVal(n),
                    expr,
                )
        self._occ_cache[key] = expr
        return expr

    def select_occ(self, t: int, path_expr) -> z3.ExprRef:
        """``occ`` at a *symbolic* path index."""
        if isinstance(path_expr, int):
            return self.occ(t, path_expr)
        expr: z3.ExprRef = z3.IntVal(NONE)
        for p in range(len(self.paths)):
            expr = z3.If(path_expr == p, self.occ(t, p), expr)
        return expr

    def select_parent_occ(self, t: int, path_expr) -> z3.ExprRef:
        """Node occupying the *parent directory* of a symbolic path index."""
        if isinstance(path_expr, int):
            pi = self.paths.parent_idx[self.paths.canon_idx[path_expr]]
            return z3.IntVal(NONE) if pi == NONE else self.occ(t, pi)
        expr: z3.ExprRef = z3.IntVal(NONE)
        for p in range(len(self.paths)):
            pi = self.paths.parent_idx[self.paths.canon_idx[p]]
            value = z3.IntVal(NONE) if pi == NONE else self.occ(t, pi)
            expr = z3.If(path_expr == p, value, expr)
        return expr

    def select_static(self, path_expr, table: Sequence[int]) -> z3.ExprRef:
        """Lift a static per-path integer table to a symbolic path index."""
        if isinstance(path_expr, int):
            return z3.IntVal(table[path_expr])
        expr: z3.ExprRef = z3.IntVal(NONE)
        for p in range(len(self.paths)):
            expr = z3.If(path_expr == p, z3.IntVal(table[p]), expr)
        return expr

    def select_in(self, path_expr, allowed: Iterable[int]) -> z3.BoolRef:
        """``path_expr`` is one of *allowed* (a static set of path indices)."""
        allowed = tuple(allowed)
        if isinstance(path_expr, int):
            return z3.BoolVal(path_expr in allowed)
        if not allowed:
            return z3.BoolVal(False)
        return z3.Or([path_expr == p for p in allowed])

    def node_in(self, node_expr, nodes: Iterable[int]) -> z3.BoolRef:
        nodes = tuple(nodes)
        if not nodes:
            return z3.BoolVal(False)
        return z3.Or([node_expr == n for n in nodes])

    def select_node_field(self, node_expr, field_vars: Sequence) -> z3.ExprRef:
        """Read a per-node state variable at a symbolic node index."""
        expr: z3.ExprRef = z3.IntVal(NONE)
        for n in range(self.num_nodes):
            expr = z3.If(node_expr == n, field_vars[n], expr)
        return expr

    def select_node_bool(self, node_expr, field_vars: Sequence) -> z3.BoolRef:
        expr: z3.BoolRef = z3.BoolVal(False)
        for n in range(self.num_nodes):
            expr = z3.If(node_expr == n, field_vars[n], expr)
        return expr

    # -- symlink / hard-link dereferencing -----------------------------------
    def canonical_lookup_path(self, t: int, path_expr):
        """Path a lookup canonicalises to after resolving a final-component symlink.

        Both macOS Seatbelt and the Linux VFS match policy against the resolved
        path, so an attacker cannot launder a denied target through a symlink --
        the model reflects that rather than assuming a naive textual match.
        """
        if not self.symlink_nodes:
            return path_expr
        occ = self.select_occ(t, path_expr)
        base = path_expr if not isinstance(path_expr, int) else z3.IntVal(path_expr)
        expr = base
        for s in self.symlink_nodes:
            expr = z3.If(occ == s, self.sym_target[t][s], expr)
        return expr

    def resolve(self, t: int, path_expr) -> z3.ExprRef:
        """Node a lookup reaches, following a final-component symlink once."""
        if not self.symlink_nodes:
            return self.select_occ(t, path_expr)
        return self.select_occ(t, self.canonical_lookup_path(t, path_expr))

    def deref_inode(self, t: int, node_expr) -> z3.ExprRef:
        """Inode behind a directory entry (hard links alias another inode)."""
        if not self.hardlink_nodes:
            return node_expr
        expr = node_expr
        for h in self.hardlink_nodes:
            expr = z3.If(node_expr == h, self.link_target[t][h], expr)
        return expr

    # -- helpers used by properties ------------------------------------------
    def is_dir(self, node_expr) -> z3.BoolRef:
        return self.node_in(node_expr, self.dir_nodes)

    def is_file(self, node_expr) -> z3.BoolRef:
        return self.node_in(node_expr, self.file_nodes + self.hardlink_nodes)

    def has_no_children(self, t: int, node_expr) -> z3.BoolRef:
        return z3.And(
            [
                z3.Not(z3.And(self.exists[t][n], self.parent[t][n] == node_expr))
                for n in range(1, self.num_nodes)
            ]
        )

    def describe_state(self, model: z3.ModelRef, t: int) -> list[str]:
        """Human-readable snapshot of the filesystem at step ``t``."""
        out: list[str] = []
        for p in range(len(self.paths)):
            if self.paths.canon_idx[p] != p:
                continue
            node = model.eval(self.occ(t, p), model_completion=True).as_long()
            if node == NONE:
                continue
            dirty = z3.is_true(model.eval(self.dirty[t][node], model_completion=True))
            born = model.eval(self.canon[t][node], model_completion=True).as_long()
            tag = self.kinds[node]
            extra = ""
            if born != NONE and born != p:
                extra = f" born={self.paths.name(born)}"
            if dirty:
                extra += " [modified]"
            out.append(f"{self.paths.name(p)} -> inode#{node} ({tag}){extra}")
        return out
