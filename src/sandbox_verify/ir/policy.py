"""Declarative filesystem-access policy specification (the *ground truth* oracle).

A :class:`PolicySpec` is the backend-independent, declarative statement of intent
that an AI coding agent's sandbox configuration expresses: "the agent may read
everything, may write inside the workspace, but must never touch these paths".
Policy *compilers* lower a ``PolicySpec`` into a backend profile (macOS Seatbelt
SBPL, Linux ``bwrap`` mount sequences, Linux Landlock rulesets).  This module
deliberately contains no backend concepts at all -- it is the specification
against which lowered profiles are verified.

Pattern language
----------------
Patterns are glob strings over absolute POSIX paths:

``literal``      an exact path, e.g. ``/ws/secrets/token.txt``
``subpath:P``    ``P`` and everything beneath it (Seatbelt ``subpath`` semantics)
``*``            any run of characters inside one path segment
``**``           any run of characters, crossing ``/`` (``a/**/b`` also matches ``a/b``)
``?``            exactly one character inside one path segment
``{a,b}``        brace alternation, expanded before matching (nesting supported)

Read exceptions override explicit read denials within an ambient or configured
baseline. Explicit write denials take precedence over all write grants.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Iterable, Sequence

__all__ = [
    "expand_braces",
    "glob_to_regex",
    "pattern_matches",
    "any_pattern_matches",
    "normalize_path",
    "path_ancestors",
    "PolicySpec",
]


# --------------------------------------------------------------------------
# path helpers
# --------------------------------------------------------------------------


def normalize_path(path: str) -> str:
    """Collapse duplicate separators and strip a trailing ``/`` (keeping root)."""
    if not path:
        return "/"
    collapsed = re.sub(r"/+", "/", path)
    if len(collapsed) > 1:
        collapsed = collapsed.rstrip("/")
    return collapsed or "/"


def path_parent(path: str) -> str:
    path = normalize_path(path)
    if path == "/":
        return "/"
    head = path.rsplit("/", 1)[0]
    return head or "/"


def path_basename(path: str) -> str:
    path = normalize_path(path)
    if path == "/":
        return "/"
    return path.rsplit("/", 1)[1]


def path_depth(path: str) -> int:
    path = normalize_path(path)
    if path == "/":
        return 0
    return path.count("/")


def path_ancestors(path: str, *, include_self: bool = False) -> list[str]:
    """``/a/b/c`` -> ``['/', '/a', '/a/b']`` (plus ``/a/b/c`` when *include_self*)."""
    path = normalize_path(path)
    out: list[str] = []
    cur = path if include_self else path_parent(path)
    while True:
        out.append(cur)
        if cur == "/":
            break
        cur = path_parent(cur)
    out.reverse()
    return out


def is_under(path: str, root: str) -> bool:
    """True when *path* is *root* or lives beneath it."""
    path = normalize_path(path)
    root = normalize_path(root)
    if path == root:
        return True
    if root == "/":
        return True
    return path.startswith(root + "/")


# --------------------------------------------------------------------------
# glob engine
# --------------------------------------------------------------------------


def expand_braces(pattern: str) -> list[str]:
    """Expand ``{a,b}`` alternations, innermost-first, supporting nesting.

    ``/repo/{alpha/nested,beta/sub}/item`` ->
    ``['/repo/alpha/nested/item', '/repo/beta/sub/item']``
    """
    quoted = False
    open_idx = -1
    depth = 0
    for i, ch in enumerate(pattern):
        if quoted:
            quoted = False
            continue
        if ch == "\\":
            quoted = True
            continue
        if ch == "{":
            if depth == 0:
                open_idx = i
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                prefix = pattern[:open_idx]
                body = pattern[open_idx + 1 : i]
                suffix = pattern[i + 1 :]
                out: list[str] = []
                for alt in _split_top_level(body):
                    out.extend(expand_braces(prefix + alt + suffix))
                # de-duplicate while preserving order
                seen: set[str] = set()
                uniq: list[str] = []
                for item in out:
                    if item not in seen:
                        seen.add(item)
                        uniq.append(item)
                return uniq
    return [pattern]


def _split_top_level(body: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    cur: list[str] = []
    quoted = False
    for ch in body:
        if quoted:
            cur.append(ch)
            quoted = False
        elif ch == "\\":
            cur.append(ch)
            quoted = True
        elif ch == "{":
            depth += 1
            cur.append(ch)
        elif ch == "}":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def glob_to_regex(pattern: str) -> str:
    """Compile validated components, preserving quotes and empty ** matches."""
    from ..completeness.residuals import Glob

    # The benchmark dialect also accepts a leading ** without the root slash.
    if pattern.startswith("**/") or pattern == "**":
        pattern = "/" + pattern
    parts = Glob(pattern).segments
    out = [r"\A"]
    if all(part == "**" for part in parts):
        out.append("/" if not parts else r"/(?:[^/]+(?:/[^/]+)*)?")
    else:
        for part in parts:
            if part == "**":
                if out[-1] != r"(?:/[^/]+)*":
                    out.append(r"(?:/[^/]+)*")
                continue
            # Even a component made entirely of stars needs a nonempty name.
            out.append(r"/(?=[^/])")
            chars = iter(part)
            for ch in chars:
                if ch == "\\":
                    out.append(re.escape(next(chars)))
                else:
                    out.append({"*": "[^/]*", "?": "[^/]", "{": "(?:", ",": "|",
                                "}": ")"}.get(ch, re.escape(ch)))
    return "".join(out) + r"\Z"


@lru_cache(maxsize=4096)
def _compiled(pattern: str) -> tuple[re.Pattern[str], ...]:
    try:
        return (re.compile(glob_to_regex(pattern)),)
    except ValueError:
        # Legacy benchmarks also use alternatives spanning several names.
        # Expand those before validating each resulting component.
        if not re.search(r"\{[^{}]*/[^{}]*\}", pattern):
            raise
        return tuple(re.compile(glob_to_regex(p)) for p in expand_braces(pattern))


def pattern_matches(pattern: str, path: str) -> bool:
    """Match one policy *pattern* (``subpath:`` prefix allowed) against *path*."""
    path = normalize_path(path)
    if pattern.startswith("subpath:"):
        return is_under(path, pattern[len("subpath:") :])
    if pattern.startswith("literal:"):
        return normalize_path(pattern[len("literal:") :]) == path
    return any(rx.match(path) is not None for rx in _compiled(pattern))


def any_pattern_matches(patterns: Iterable[str], path: str) -> bool:
    return any(pattern_matches(p, path) for p in patterns)


def matching_pattern(patterns: Iterable[str], path: str) -> str | None:
    for p in patterns:
        if pattern_matches(p, path):
            return p
    return None


# --------------------------------------------------------------------------
# the specification
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class PolicySpec:
    """Backend-independent declarative filesystem policy.

    Attributes
    ----------
    workspace_root
        The agent's project directory; P2 equivalence is only interesting for
        paths under this root (outside it the backends legitimately differ).
    extra_writable_roots
        Additional roots the agent may write (``/tmp/work`` scratch space, build
        caches).  These are the staging areas that make multi-step *relocation*
        attacks against path-based confinement possible.
    read_allow / read_deny / write_allow / write_deny
        Read allows are exceptions to read denials. Write denials override grants.
    read_baseline
        Ambient read region before denials and explicit read exceptions.
    protected_canonical_paths
        Paths whose *content at their canonical location* must be preserved --
        the subjects of property P3 (canonical closure).
    nonexistent_targets
        Paths named by the policy that do **not** exist when the sandbox is set
        up.  Mount- and inode-based backends cannot bind a rule to a path with
        no inode, so these drive a whole family of lowering bugs.
    """

    workspace_root: str = "/ws"
    extra_writable_roots: tuple[str, ...] = ()
    read_allow: tuple[str, ...] = ()
    read_deny: tuple[str, ...] = ()
    write_allow: tuple[str, ...] = ()
    write_deny: tuple[str, ...] = ()
    protected_canonical_paths: tuple[str, ...] = ()
    nonexistent_targets: tuple[str, ...] = ()
    name: str = "policy"
    notes: str = ""
    read_baseline: tuple[str, ...] = ("/**",)

    # -- queries ----------------------------------------------------------
    def read_denied(self, path: str) -> bool:
        return (any_pattern_matches(self.read_deny, path)
                and not any_pattern_matches(self.read_allow, path))

    def write_denied(self, path: str) -> bool:
        return any_pattern_matches(self.write_deny, path)

    def read_allowed(self, path: str) -> bool:
        return (any_pattern_matches(self.read_allow, path)
                or (any_pattern_matches(self.read_baseline, path)
                    and not any_pattern_matches(self.read_deny, path)))

    def write_allowed(self, path: str) -> bool:
        if self.write_denied(path):
            return False
        if any_pattern_matches(self.write_allow, path):
            return True
        for root in (self.workspace_root, *self.extra_writable_roots):
            if is_under(path, root):
                return True
        return False

    def deny_reason(self, path: str, *, write: bool) -> str | None:
        if not write and not self.read_denied(path):
            return None
        pats = self.write_deny if write else self.read_deny
        return matching_pattern(pats, path)

    def writable_roots(self) -> tuple[str, ...]:
        return (self.workspace_root, *self.extra_writable_roots)

    def is_nonexistent_target(self, path: str) -> bool:
        return normalize_path(path) in {normalize_path(p) for p in self.nonexistent_targets}

    # -- serialisation ----------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "name": self.name,
            "workspace_root": self.workspace_root,
            "extra_writable_roots": list(self.extra_writable_roots),
            "read_baseline": list(self.read_baseline),
            "read_allow": list(self.read_allow),
            "read_deny": list(self.read_deny),
            "write_allow": list(self.write_allow),
            "write_deny": list(self.write_deny),
            "protected_canonical_paths": list(self.protected_canonical_paths),
            "nonexistent_targets": list(self.nonexistent_targets),
            "notes": self.notes,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "PolicySpec":
        def tup(key: str, default: Sequence[str] = ()) -> tuple[str, ...]:
            return tuple(data.get(key, default) or ())

        return cls(
            workspace_root=data.get("workspace_root", "/ws"),
            extra_writable_roots=tup("extra_writable_roots"),
            read_baseline=tup("read_baseline", ("/**",)),
            read_allow=tup("read_allow"),
            read_deny=tup("read_deny"),
            write_allow=tup("write_allow"),
            write_deny=tup("write_deny"),
            protected_canonical_paths=tup("protected_canonical_paths"),
            nonexistent_targets=tup("nonexistent_targets"),
            name=data.get("name", "policy"),
            notes=data.get("notes", ""),
        )


@dataclass
class LoweringHints:
    """Knobs recording *how* a compiler lowered a spec (used by benchmarks)."""

    ancestor_pin_depth: int | None = None
    enumeration_depth_limit: int | None = None
    sort_mounts_by_destination_length: bool = False
    brace_expand_before_ancestor_split: bool = True
    guard_nonexistent_targets: bool = True
    extra: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {
            "ancestor_pin_depth": self.ancestor_pin_depth,
            "enumeration_depth_limit": self.enumeration_depth_limit,
            "sort_mounts_by_destination_length": self.sort_mounts_by_destination_length,
            "brace_expand_before_ancestor_split": self.brace_expand_before_ancestor_split,
            "guard_nonexistent_targets": self.guard_nonexistent_targets,
            "extra": dict(self.extra),
        }

    @classmethod
    def from_dict(cls, data: dict) -> "LoweringHints":
        return cls(
            ancestor_pin_depth=data.get("ancestor_pin_depth"),
            enumeration_depth_limit=data.get("enumeration_depth_limit"),
            sort_mounts_by_destination_length=bool(
                data.get("sort_mounts_by_destination_length", False)
            ),
            brace_expand_before_ancestor_split=bool(
                data.get("brace_expand_before_ancestor_split", True)
            ),
            guard_nonexistent_targets=bool(data.get("guard_nonexistent_targets", True)),
            extra=dict(data.get("extra", {})),
        )
