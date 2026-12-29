"""Typed IR for macOS Seatbelt SBPL profiles (the *rule-list* backend family).

An SBPL profile is an ordered list of ``(allow|deny) <operation> <filter>`` rules
evaluated with **last-match-wins** precedence over an **operation-specificity
lattice**: a rule written for ``file-write*`` also governs ``file-write-unlink``,
and a rule for ``default`` governs everything.  A concrete access is decided by
the *last* rule in the list whose operation is an ancestor-or-self of the
requested operation and whose filter matches the request.

Two kernel facts this IR must model faithfully (both probed against
``/usr/bin/sandbox-exec`` rather than assumed):

1. On a case-insensitive APFS volume the kernel canonicalises the lookup path to
   the **on-disk node case** *before* filter matching.  A naive uppercase alias
   (``/ws/PRIVATE.CFG``) therefore does **not** bypass a lowercase ``literal``
   or ``subpath`` filter.  :class:`SBPLProfile.case_insensitive_fs` plus
   :attr:`SBPLProfile.canonical_nodes` model this, and the verifier uses it to
   keep the false-positive rate at zero.
2. Filters match the *textual, fully canonicalised* path, never the inode.  That
   is precisely why relocating a protected subtree out of the pinned path prefix
   defeats an otherwise correct rule list -- the subject of properties P1/P3.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Sequence

from .policy import is_under, normalize_path

__all__ = [
    "Decision",
    "ALLOW",
    "DENY",
    "Operation",
    "OPERATION_PARENT",
    "operation_ancestors",
    "operation_governs",
    "VnodeType",
    "FcntlCommand",
    "AccessRequest",
    "Filter",
    "LiteralFilter",
    "SubpathFilter",
    "RegexFilter",
    "VnodeTypeFilter",
    "FcntlCommandFilter",
    "RequireAll",
    "RequireAny",
    "RequireNot",
    "SBPLRule",
    "SBPLProfile",
    "filter_from_dict",
]


# --------------------------------------------------------------------------
# decisions and the operation-specificity lattice
# --------------------------------------------------------------------------

Decision = str
ALLOW: Decision = "allow"
DENY: Decision = "deny"


class Operation:
    DEFAULT = "default"
    FILE_ALL = "file*"
    FILE_READ_ALL = "file-read*"
    FILE_READ_DATA = "file-read-data"
    FILE_READ_METADATA = "file-read-metadata"
    FILE_WRITE_ALL = "file-write*"
    FILE_WRITE_DATA = "file-write-data"
    FILE_WRITE_CREATE = "file-write-create"
    FILE_WRITE_UNLINK = "file-write-unlink"
    FILE_WRITE_MODE = "file-write-mode"
    SYSTEM_FCNTL = "system-fcntl"


#: Parent in the Seatbelt operation hierarchy; ``None`` marks the lattice top.
OPERATION_PARENT: dict[str, str | None] = {
    Operation.DEFAULT: None,
    Operation.FILE_ALL: Operation.DEFAULT,
    Operation.FILE_READ_ALL: Operation.FILE_ALL,
    Operation.FILE_READ_DATA: Operation.FILE_READ_ALL,
    Operation.FILE_READ_METADATA: Operation.FILE_READ_ALL,
    Operation.FILE_WRITE_ALL: Operation.FILE_ALL,
    Operation.FILE_WRITE_DATA: Operation.FILE_WRITE_ALL,
    Operation.FILE_WRITE_CREATE: Operation.FILE_WRITE_ALL,
    Operation.FILE_WRITE_UNLINK: Operation.FILE_WRITE_ALL,
    Operation.FILE_WRITE_MODE: Operation.FILE_WRITE_ALL,
    # system-fcntl is a sibling of file*, not a child of it.
    Operation.SYSTEM_FCNTL: Operation.DEFAULT,
}


def operation_ancestors(op: str) -> tuple[str, ...]:
    """``file-write-unlink`` -> ``('file-write-unlink','file-write*','file*','default')``."""
    if op not in OPERATION_PARENT:
        raise KeyError(f"unknown SBPL operation {op!r}")
    chain: list[str] = []
    cur: str | None = op
    while cur is not None:
        chain.append(cur)
        cur = OPERATION_PARENT[cur]
    return tuple(chain)


def operation_governs(rule_op: str, requested_op: str) -> bool:
    """True when a rule written for *rule_op* decides a *requested_op* access."""
    return rule_op in operation_ancestors(requested_op)


class VnodeType:
    REGULAR_FILE = "REGULAR-FILE"
    DIRECTORY = "DIRECTORY"
    SYMLINK = "SYMLINK"
    ANY = "ANY"


class FcntlCommand:
    """A few real ``fcntl(2)`` command ids used by ``(system-fcntl)`` filters."""

    F_GETFL = 3
    F_SETFL = 4
    F_GETPATH = 50
    F_PREALLOCATE = 42
    F_PUNCHHOLE = 99
    F_BARRIERFSYNC = 85


@dataclass(frozen=True)
class AccessRequest:
    """One concrete access the SBPL evaluator is asked to decide."""

    path: str
    operation: str
    vnode_type: str = VnodeType.ANY
    fcntl_command: int | None = None


# --------------------------------------------------------------------------
# filter AST
# --------------------------------------------------------------------------


class Filter:
    """Base class of the SBPL filter AST."""

    kind: str = "filter"

    def matches(self, req: AccessRequest) -> bool:  # pragma: no cover - abstract
        raise NotImplementedError

    def to_dict(self) -> dict:  # pragma: no cover - abstract
        raise NotImplementedError

    def to_sbpl(self) -> str:  # pragma: no cover - abstract
        raise NotImplementedError


@dataclass(frozen=True)
class LiteralFilter(Filter):
    path: str
    kind: str = field(default="literal", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return normalize_path(req.path) == normalize_path(self.path)

    def to_dict(self) -> dict:
        return {"kind": "literal", "path": self.path}

    def to_sbpl(self) -> str:
        return f'(literal "{self.path}")'


@dataclass(frozen=True)
class SubpathFilter(Filter):
    path: str
    kind: str = field(default="subpath", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return is_under(req.path, self.path)

    def to_dict(self) -> dict:
        return {"kind": "subpath", "path": self.path}

    def to_sbpl(self) -> str:
        return f'(subpath "{self.path}")'


@dataclass(frozen=True)
class RegexFilter(Filter):
    pattern: str
    kind: str = field(default="regex", init=False)

    def matches(self, req: AccessRequest) -> bool:
        import re

        return re.search(self.pattern, normalize_path(req.path)) is not None

    def to_dict(self) -> dict:
        return {"kind": "regex", "pattern": self.pattern}

    def to_sbpl(self) -> str:
        return f'(regex #"{self.pattern}")'


@dataclass(frozen=True)
class VnodeTypeFilter(Filter):
    vnode_type: str
    kind: str = field(default="vnode-type", init=False)

    def matches(self, req: AccessRequest) -> bool:
        if req.vnode_type == VnodeType.ANY:
            return True
        return req.vnode_type == self.vnode_type

    def to_dict(self) -> dict:
        return {"kind": "vnode-type", "vnode_type": self.vnode_type}

    def to_sbpl(self) -> str:
        return f"(vnode-type {self.vnode_type})"


@dataclass(frozen=True)
class FcntlCommandFilter(Filter):
    commands: tuple[int, ...]
    kind: str = field(default="fcntl-command", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return req.fcntl_command is not None and req.fcntl_command in self.commands

    def to_dict(self) -> dict:
        return {"kind": "fcntl-command", "commands": list(self.commands)}

    def to_sbpl(self) -> str:
        body = " ".join(str(c) for c in self.commands)
        return f"(fcntl-command {body})"


@dataclass(frozen=True)
class RequireAll(Filter):
    children: tuple[Filter, ...]
    kind: str = field(default="require-all", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return all(c.matches(req) for c in self.children)

    def to_dict(self) -> dict:
        return {"kind": "require-all", "children": [c.to_dict() for c in self.children]}

    def to_sbpl(self) -> str:
        return "(require-all " + " ".join(c.to_sbpl() for c in self.children) + ")"


@dataclass(frozen=True)
class RequireAny(Filter):
    children: tuple[Filter, ...]
    kind: str = field(default="require-any", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return any(c.matches(req) for c in self.children)

    def to_dict(self) -> dict:
        return {"kind": "require-any", "children": [c.to_dict() for c in self.children]}

    def to_sbpl(self) -> str:
        return "(require-any " + " ".join(c.to_sbpl() for c in self.children) + ")"


@dataclass(frozen=True)
class RequireNot(Filter):
    child: Filter
    kind: str = field(default="require-not", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return not self.child.matches(req)

    def to_dict(self) -> dict:
        return {"kind": "require-not", "child": self.child.to_dict()}

    def to_sbpl(self) -> str:
        return f"(require-not {self.child.to_sbpl()})"


@dataclass(frozen=True)
class AnyFilter(Filter):
    """The implicit filter of an unfiltered rule such as ``(deny default)``."""

    kind: str = field(default="any", init=False)

    def matches(self, req: AccessRequest) -> bool:
        return True

    def to_dict(self) -> dict:
        return {"kind": "any"}

    def to_sbpl(self) -> str:
        return ""


def filter_from_dict(data: dict | None) -> Filter:
    if data is None:
        return AnyFilter()
    kind = data["kind"]
    if kind == "literal":
        return LiteralFilter(data["path"])
    if kind == "subpath":
        return SubpathFilter(data["path"])
    if kind == "regex":
        return RegexFilter(data["pattern"])
    if kind == "vnode-type":
        return VnodeTypeFilter(data["vnode_type"])
    if kind == "fcntl-command":
        return FcntlCommandFilter(tuple(data["commands"]))
    if kind == "require-all":
        return RequireAll(tuple(filter_from_dict(c) for c in data["children"]))
    if kind == "require-any":
        return RequireAny(tuple(filter_from_dict(c) for c in data["children"]))
    if kind == "require-not":
        return RequireNot(filter_from_dict(data["child"]))
    if kind == "any":
        return AnyFilter()
    raise ValueError(f"unknown filter kind {kind!r}")


# --------------------------------------------------------------------------
# rules and profiles
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class SBPLRule:
    decision: Decision
    operation: str
    filter: Filter = field(default_factory=AnyFilter)
    comment: str = ""

    def governs(self, req: AccessRequest) -> bool:
        return operation_governs(self.operation, req.operation) and self.filter.matches(req)

    def to_dict(self) -> dict:
        return {
            "decision": self.decision,
            "operation": self.operation,
            "filter": self.filter.to_dict(),
            "comment": self.comment,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "SBPLRule":
        return cls(
            decision=data["decision"],
            operation=data["operation"],
            filter=filter_from_dict(data.get("filter")),
            comment=data.get("comment", ""),
        )

    def to_sbpl(self) -> str:
        body = self.filter.to_sbpl()
        inner = f"{self.decision} {self.operation}"
        return f"({inner} {body})" if body else f"({inner})"


@dataclass
class SBPLProfile:
    """Ordered SBPL rule list with last-match-wins precedence.

    ``rules[0]`` is conventionally the profile-wide default
    (``(deny default)`` / ``(allow default)``); later rules override earlier ones.
    """

    rules: tuple[SBPLRule, ...] = ()
    #: Modelled filesystem is case-insensitive *and* case-preserving (APFS).
    case_insensitive_fs: bool = False
    #: Canonical on-disk spelling of every node in the modelled world.  Lookup
    #: paths are normalised to these before filter matching (kernel behaviour).
    canonical_nodes: tuple[str, ...] = ()
    name: str = "profile"
    notes: str = ""

    # -- canonicalisation --------------------------------------------------
    def canonicalize(self, path: str) -> str:
        """Map a lookup path onto its canonical on-disk case spelling."""
        path = normalize_path(path)
        if not self.case_insensitive_fs or path == "/" or not path.startswith("/"):
            return path
        path_parts = path.split("/")[1:]
        lowered_parts = tuple(seg.lower() for seg in path_parts)
        best_parts: tuple[str, ...] = ()
        for node in self.canonical_nodes:
            cand = normalize_path(node)
            if cand == "/" or not cand.startswith("/"):
                continue
            cand_parts = cand.split("/")[1:]
            depth = len(cand_parts)
            if depth <= len(best_parts) or depth > len(path_parts):
                continue
            if tuple(seg.lower() for seg in cand_parts) == lowered_parts[:depth]:
                best_parts = tuple(cand_parts)
                if depth == len(path_parts):
                    break
        if best_parts:
            return "/" + "/".join((*best_parts, *path_parts[len(best_parts) :]))
        return path

    # -- evaluation --------------------------------------------------------
    def explain(self, req: AccessRequest) -> tuple[Decision, int, SBPLRule | None]:
        """Return ``(decision, rule_index, rule)`` of the winning (last) match."""
        effective = AccessRequest(
            path=self.canonicalize(req.path),
            operation=req.operation,
            vnode_type=req.vnode_type,
            fcntl_command=req.fcntl_command,
        )
        winner_idx = -1
        winner: SBPLRule | None = None
        for idx, rule in enumerate(self.rules):
            if rule.governs(effective):
                winner_idx = idx
                winner = rule
        if winner is None:
            return DENY, -1, None
        return winner.decision, winner_idx, winner

    def decide(self, req: AccessRequest) -> Decision:
        return self.explain(req)[0]

    def permits(self, req: AccessRequest) -> bool:
        return self.decide(req) == ALLOW

    # -- serialisation -----------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "backend": "sbpl",
            "name": self.name,
            "rules": [r.to_dict() for r in self.rules],
            "case_insensitive_fs": self.case_insensitive_fs,
            "canonical_nodes": list(self.canonical_nodes),
            "notes": self.notes,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "SBPLProfile":
        return cls(
            rules=tuple(SBPLRule.from_dict(r) for r in data.get("rules", [])),
            case_insensitive_fs=bool(data.get("case_insensitive_fs", False)),
            canonical_nodes=tuple(data.get("canonical_nodes", []) or ()),
            name=data.get("name", "profile"),
            notes=data.get("notes", ""),
        )

    def to_sbpl(self) -> str:
        lines = ["(version 1)"]
        for rule in self.rules:
            if rule.comment:
                lines.append(f"; {rule.comment}")
            lines.append(rule.to_sbpl())
        return "\n".join(lines)

    def with_rules(self, extra: Iterable[SBPLRule]) -> "SBPLProfile":
        return SBPLProfile(
            rules=self.rules + tuple(extra),
            case_insensitive_fs=self.case_insensitive_fs,
            canonical_nodes=self.canonical_nodes,
            name=self.name,
            notes=self.notes,
        )


def deny_default(rules: Sequence[SBPLRule]) -> tuple[SBPLRule, ...]:
    return (SBPLRule(DENY, Operation.DEFAULT, AnyFilter(), "profile-wide default"), *rules)
