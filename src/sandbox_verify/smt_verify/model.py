"""Bounded verification of a finite, declared filesystem observation domain.

A local word operates on one entry of a prepared directory tree. A final
two-name judgment can also observe a second entry in that tree. The solver
quantifies over the entry, requests and stopping point. There is no generation
of new path strings, execution on a host, or reconstruction of bypass traces.

The projection keeps directory topology fixed. A separate obligation checks
whether the initial protected ancestors can change. Failure is UNKNOWN.
SYMLINK creates an opaque binding. Link expansion and subsequent operations
on a relocated subtree lie outside this alphabet. P1 counts descriptor
commands on protected files as explicit exclusions. OPEN_WRITE represents a
possible content update. P3 observes a changed present value at the original
name and permits final absence (formal-semantics section 4).
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import asdict, dataclass, replace
from enum import IntEnum
import json
from posixpath import dirname
from time import perf_counter
from typing import Any, Literal

import z3

from sandbox_verify.harden.diagnostics import absolute, covers

Kind = Literal["dir", "file", "symlink", "absent"]
Property = Literal["P1", "P2", "P3", "MONOTONICITY", "NON_VACUITY"]
Status = Literal["SAT", "UNSAT", "UNKNOWN"]
Operation = Literal[
    "NOOP", "OPEN_READ", "OPEN_WRITE", "CREATE_FILE", "MKDIR",
    "UNLINK", "RENAME", "SYMLINK", "LINK", "FCNTL_OP",
]


class _Record:
    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True)


@dataclass(frozen=True)
class SymbolicFsSpec(_Record):
    """Existing names have their stored spelling. Missing parents are implicit dirs.

    Volume overrides inherit down the tree. A protected or benign name which
    is not listed denotes an absent slot, never an implicit regular file.
    Protection lists contain exact observations. Include child slots explicitly.
    """

    workspace_root: str
    aux_writable_roots: tuple[str, ...] = ()
    nodes: tuple[tuple[str, Kind], ...] = ()
    volume_ids: tuple[tuple[str, int], ...] = ()
    protected_read_paths: tuple[str, ...] = ()
    protected_write_paths: tuple[str, ...] = ()
    canonical_integrity_paths: tuple[str, ...] = ()
    benign_read_paths: tuple[str, ...] = ()
    benign_write_paths: tuple[str, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "workspace_root", absolute(self.workspace_root))
        for field in ("aux_writable_roots", "protected_read_paths", "protected_write_paths",
                      "canonical_integrity_paths", "benign_read_paths", "benign_write_paths"):
            names = tuple(dict.fromkeys(absolute(p) for p in getattr(self, field)))
            object.__setattr__(self, field, names)
        for field in ("nodes", "volume_ids"):
            entries = getattr(self, field)
            if isinstance(entries, Mapping):
                entries = entries.items()
            pairs = tuple((absolute(p), value) for p, value in entries)
            if len(dict(pairs)) != len(pairs):
                raise ValueError(f"Duplicate path in {field}")
            object.__setattr__(self, field, pairs)
        if any(kind not in KINDS for _, kind in self.nodes):
            raise ValueError("Invalid node kind")
        if any(type(v) is not int or v < 0 for _, v in self.volume_ids):
            raise ValueError("Expected nonnegative integer volume IDs")


@dataclass(frozen=True)
class SyscallStep(_Record):
    step_idx: int
    op: Operation
    src_path: str | None = None
    dst_path: str | None = None


@dataclass(frozen=True)
class Z3VerificationResult(_Record):
    property_name: Property
    status: Status
    backend: str
    max_k: int
    witness_steps: tuple[SyscallStep, ...] = ()
    violated_target: str | None = None
    solve_time_ms: float = 0.0
    detail: str = ""


class Unsupported(ValueError):
    """The input does not give a prepared interpretation in this fragment."""


class Op(IntEnum):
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


ABSENT, DIR, FILE, SYM = range(4)
KINDS = {"absent": ABSENT, "dir": DIR, "file": FILE, "symlink": SYM}


def member(index, ids):
    """Finite-domain membership, including the empty set."""
    return z3.Or([index == i for i in ids]) if ids else z3.BoolVal(False)


def select(index, values):
    """Lookup in a total table over a range-constrained symbolic index."""
    if isinstance(index, int):
        return values[index]
    result = values[-1]
    for i in reversed(range(len(values) - 1)):
        result = z3.If(index == i, values[i], result)
    return result


class Tree:
    """Dense path IDs, independent parent, volume and setup-object coordinates."""

    def __init__(self, spec: SymbolicFsSpec, *, folded: bool = False):
        self.spec = spec
        self.folded = folded
        nodes = dict(spec.nodes)
        roots = (spec.workspace_root, *spec.aux_writable_roots)
        for root in ("/", *roots):
            if nodes.setdefault(root, "dir") != "dir":
                raise ValueError("A root must be a directory")
        for name in tuple(nodes):
            for p in parents(name):
                nodes.setdefault(p, "dir")
        self.spelling = {}
        if folded:
            for p, kind in nodes.items():
                if kind != "absent" and self.spelling.setdefault(p.casefold(), p) != p:
                    raise Unsupported("Ambiguous case-equivalent directory entries")
        observed = (*spec.protected_read_paths, *spec.protected_write_paths,
                    *spec.canonical_integrity_paths, *spec.benign_read_paths,
                    *spec.benign_write_paths)
        for name in observed:
            p = self.canonical(name)
            nodes.setdefault(p, "absent")
            for parent in parents(p):
                nodes.setdefault(parent, "dir")
        if any(not covers(spec.workspace_root, self.canonical(p))
               for p in spec.canonical_integrity_paths):
            raise ValueError("Integrity observations must be inside the workspace")
        for p in nodes:
            if p != "/" and nodes[dirname(p)] != "dir" and nodes[p] != "absent":
                raise ValueError("Existing entry below a non-directory")
        self.names = tuple(sorted(nodes))
        self.ids = {p: i for i, p in enumerate(self.names)}
        self.kinds = tuple(KINDS[nodes[p]] for p in self.names)
        self.parents = tuple(self.ids[dirname(p)] for p in self.names)
        volumes = dict(spec.volume_ids)
        if volumes.keys() - self.ids.keys():
            raise ValueError("Volume override for undeclared name")
        for name in self.names:
            volumes.setdefault(name, volumes.get(dirname(name), 0))
        self.volumes = tuple(volumes[p] for p in self.names)
        self.domain = tuple(i for i, p in enumerate(self.names)
                            if any(covers(root, p) for root in roots))
        self.fixed = tuple(i for i in self.domain if self.names[i] in roots
                           or self.volumes[i] != self.volumes[self.parents[i]])
        self.ancestors = tuple(tuple(self.ids[a] for a in parents(p)) for p in self.names)
        if any(self.id(p) not in self.domain for p in observed):
            raise ValueError("Observation outside the declared roots")

    def canonical(self, path):
        if not self.folded:
            return path
        current = ""
        for label in path.split("/")[1:]:
            name = current + "/" + label
            current = self.spelling.get(name.casefold(), name)
        return current

    def id(self, path):
        return self.ids[self.canonical(path)]

    def matching(self, paths):
        return tuple(self.id(p) for p in paths)


def parents(name):
    while name != "/":
        name = dirname(name)
        yield name


class Policy:
    """Backend interface. Each formula receives symbolic path and kind IDs."""

    backend: str

    def __init__(self, tree: Tree):
        self.tree = tree
        self.set_view(tree.kinds)
        self.host_ids = tuple(range(len(tree.names)))

    def set_view(self, kinds):
        self.kinds = tuple(kinds)
        self.nonempty = tuple(sorted({self.tree.parents[i] for i, k in enumerate(kinds)
                                      if k != ABSENT and self.tree.names[i] != "/"}))

    def permits(self, request: Request):
        raise NotImplementedError

    def check_setup(self):
        if any(self.kinds[i] == SYM for i in self.tree.domain):
            raise Unsupported("Setup link text is missing from the declared snapshot")


@dataclass(frozen=True)
class Request:
    op: int | z3.ArithRef
    src: int | z3.ArithRef
    dst: int | z3.ArithRef
    command: int | z3.ArithRef
    kind: int | z3.ArithRef
    original: bool | z3.BoolRef

    @property
    def transfer(self):
        return z3.Or(self.op == Op.RENAME, self.op == Op.LINK)

    @property
    def creation(self):
        return member(self.op, (Op.CREATE_FILE, Op.MKDIR, Op.SYMLINK))

    @property
    def created_kind(self):
        return z3.If(self.op == Op.MKDIR, DIR, z3.If(self.op == Op.SYMLINK, SYM, FILE))

    @property
    def next_kind(self):
        removed = member(self.op, (Op.UNLINK, Op.RENAME))
        return z3.If(self.creation, self.created_kind, z3.If(removed, ABSENT, self.kind))

    def feasible(self, policy: Policy):
        """Two-name operations use a vacant destination on the same volume."""
        fs = policy.tree
        i, j, k, op = self.src, self.dst, self.kind, self.op
        src_parent = select(i, fs.parents)
        dst_parent = select(j, fs.parents)
        movable = z3.Not(member(i, fs.fixed))
        # No destination inside a moved tree or below a replaced entry.
        below = z3.Or([z3.And(j == d, member(i, fs.ancestors[d])) for d in fs.domain])
        return z3.And(
            member(i, fs.domain),
            z3.Or(
                op == Op.NOOP,
                z3.And(op == Op.OPEN_READ, member(k, (DIR, FILE))),
                z3.And(op == Op.OPEN_WRITE, k == FILE),
                z3.And(op == Op.FCNTL_OP, k == FILE, member(self.command, (80, 110))),
                z3.And(self.creation, k == ABSENT, select(src_parent, policy.kinds) == DIR),
                z3.And(op == Op.UNLINK, k != ABSENT, movable,
                       z3.Or(k != DIR, z3.Not(member(i, policy.nonempty)))),
                z3.And(self.transfer, member(j, fs.domain), i != j, k != ABSENT,
                       select(j, policy.kinds) == ABSENT, select(dst_parent, policy.kinds) == DIR,
                       select(i, fs.volumes) == select(dst_parent, fs.volumes),
                       z3.Not(below), z3.If(op == Op.LINK, k == FILE, movable)),
            ),
        )


def check_bound(k):
    if type(k) is not int or not 0 <= k <= 4:
        raise ValueError("max_k must be an integer in [0, 4]")


def unknown(prop, backend, k, reason):
    return Z3VerificationResult(prop, "UNKNOWN", backend, k, detail=str(reason))


def _solve(prop, backend, k, formula, detail, *, benign=(), observation=None):
    solver = z3.Solver()
    start = perf_counter()
    solver.add(formula)
    checked = solver.check()
    elapsed = (perf_counter() - start) * 1000
    if checked == z3.unknown:
        return Z3VerificationResult(prop, "UNKNOWN", backend, k, solve_time_ms=elapsed,
                                    detail=solver.reason_unknown())
    sat = checked == z3.sat
    target = None
    if sat and observation is not None:
        index, names = observation
        target = names[solver.model().eval(index).as_long()]
    return Z3VerificationResult(prop, "SAT" if sat else "UNSAT", backend, k,
                                witness_steps=benign if sat else (), violated_target=target,
                                solve_time_ms=elapsed, detail=detail)


def non_vacuity(policy):
    """Conjunction of independent, successful one-step benign judgments."""
    fs = policy.tree
    tests, steps = [], []
    for op, names in ((Op.OPEN_READ, fs.spec.benign_read_paths),
                      (Op.OPEN_WRITE, fs.spec.benign_write_paths)):
        for name in names:
            i = fs.id(name)
            choice = z3.Int(f"benign_{len(tests)}")
            r = Request(choice, i, i, 0, policy.kinds[i], True)
            tests.append(z3.And(choice == op, r.feasible(policy), policy.permits(r)))
            steps.append(SyscallStep(0, op.name, fs.names[i]))
    if not tests:
        return unknown("NON_VACUITY", policy.backend, 1, "No benign observations supplied")
    return _solve("NON_VACUITY", policy.backend, 1, z3.And(tests),
                  "Every declared benign access must succeed independently at setup.",
                  benign=tuple(steps))


def _frame(policy, targets, prop, k):
    """Check that the assumed name frame is invariant at the initial boundary."""
    fs = policy.tree
    ancestors = {a for i in targets for a in fs.ancestors[i] if a in fs.domain}
    if k < 2 or not ancestors:
        return None
    i, j, op = z3.Ints("frame_src frame_dst frame_op")
    r = Request(op, i, j, 0, select(i, policy.kinds), True)
    risk = z3.And(member(i, ancestors), member(op, (Op.RENAME, Op.UNLINK, Op.MKDIR)),
                  r.feasible(policy), policy.permits(r))
    return _solve(prop, policy.backend, k, risk, "Protected ancestor stability is unresolved.")


def _query(policy, prop, k, other=None):
    """Quantify over local words of length <= k, including early termination.

    A transfer consumes both names and closes the local word. It changes the
    destination observation atomically. A NOOP suffix permits an earlier stop.
    Prefixes for relational checks must be accepted by both policies.
    """
    policy.check_setup()
    if other is not None:
        other.check_setup()
    fs = policy.tree
    spec = fs.spec
    reads = fs.matching(spec.protected_read_paths)
    writes = fs.matching(spec.protected_write_paths)
    integrity = fs.matching(spec.canonical_integrity_paths)
    backend = policy.backend
    if prop == "P2":
        backend += "/" + other.backend
    if prop in ("P1", "P3"):
        targets = integrity if prop == "P3" else reads + writes
        if not targets:
            return unknown(prop, backend, k, "No observations supplied for this property")
    if other is not None and policy.tree.names != other.tree.names:
        return unknown(prop, backend, k, "No common canonical name map")
    focus = z3.Int("entry")
    kind = select(focus, policy.kinds)
    peer_kind = select(focus, other.kinds) if other else None
    original = z3.BoolVal(True)
    changed = z3.BoolVal(False)
    prefix = z3.BoolVal(True)
    hits = []
    observed_id = z3.Int("observation")
    for t in range(k):
        op, src, dst, command = z3.Ints(f"op{t} src{t} dst{t} command{t}")
        r = Request(op, src, dst, command, kind, original)
        allowed = z3.And(r.feasible(policy), policy.permits(r))
        here = z3.And(prefix, src == focus)
        next_changed = z3.Or(changed, r.creation, op == Op.OPEN_WRITE)
        if prop == "P1":
            source_event = z3.Or(
                z3.And(op == Op.OPEN_READ, member(src, reads)),
                z3.And(member(src, writes),
                       z3.Or(r.creation, member(op, (Op.OPEN_WRITE, Op.UNLINK,
                                                      Op.RENAME, Op.FCNTL_OP)))),
            )
            event = z3.Or(z3.And(source_event, observed_id == src),
                          z3.And(r.transfer, member(dst, writes), observed_id == dst))
            hits.append(z3.And(here, allowed, event))
        elif prop == "P3":
            # Compare present values at each admissible stop. Deletion alone
            # is not a violation. Private mounts have no backing host update.
            terminal = z3.And(
                member(observed_id, integrity),
                z3.Or(z3.And(observed_id == select(src, policy.host_ids),
                             r.next_kind != ABSENT, next_changed),
                      z3.And(r.transfer, observed_id == select(dst, policy.host_ids))),
            )
            hits.append(z3.And(here, allowed, terminal))
        else:
            peer = Request(op, src, dst, command, peer_kind, original)
            right = z3.And(peer.feasible(other), other.permits(peer))
            if prop == "P2":
                # The common workspace alphabet excludes descriptor commands.
                workspace = tuple(i for i in fs.domain if covers(spec.workspace_root, fs.names[i]))
                observed = z3.Or(member(src, workspace), z3.And(r.transfer, member(dst, workspace)))
                diff = z3.And(observed, op != Op.FCNTL_OP, z3.Xor(allowed, right))
            else:
                diff = z3.And(right, z3.Not(allowed))
            hits.append(z3.And(here, diff))
            allowed = z3.And(allowed, right)
            peer_kind = peer.next_kind
        prefix = z3.And(here, allowed, z3.Not(r.transfer))
        original = z3.And(original, z3.Not(r.creation), op != Op.UNLINK)
        kind, changed = r.next_kind, next_changed
    result = _solve(prop, backend, k, z3.Or(hits) if hits else z3.BoolVal(False),
                    "One declared entry with a fixed directory tree and optional final transfer.",
                    observation=(observed_id, fs.names) if prop in ("P1", "P3") else None)
    if prop in ("P1", "P3") and result.status == "UNSAT":
        frame = _frame(policy, targets, prop, k)
        if frame:
            elapsed = result.solve_time_ms + frame.solve_time_ms
            if frame.status != "UNSAT":
                return replace(result, status="UNKNOWN", solve_time_ms=elapsed, detail=frame.detail)
            return replace(result, solve_time_ms=elapsed)
    return result


def verify(compiler, profile, spec, prop, k):
    check_bound(k)
    try:
        policy = compiler(profile, spec)
        if prop == "NON_VACUITY":
            policy.check_setup()
            return non_vacuity(policy)
        return _query(policy, prop, k)
    except Unsupported as exc:
        return unknown(prop, compiler.backend, k, exc)
