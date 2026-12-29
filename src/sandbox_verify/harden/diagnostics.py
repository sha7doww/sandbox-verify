"""Shared policy inputs, path selectors and JSON records for prepared plans."""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import PurePosixPath
import re
from typing import Any, Iterable, Literal

from sandbox_verify.extractors.ast_types import (
    ExtractedLandlockProfile,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
)

Profile = ParsedSBPLProfile | ParsedBwrapProfile | ExtractedLandlockProfile
Invariant = Literal["N1", "N2", "N3", "N4", "N5", "N6", "N7", "N8"]
PathLike = str | os.PathLike[str]


class _Record:
    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True)


@dataclass(frozen=True)
class HardeningDiagnostic(_Record):
    code: str
    severity: Literal["info", "warning", "error"]
    invariant_id: Invariant
    message: str
    detail: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class HardeningConfig(_Record):
    enforce_deny_last: bool = True
    pin_glob_intermediates: bool = True
    expand_brace_ancestors: bool = True
    guard_nonexistent_targets: bool = True
    block_fcntl_commands: tuple[int, ...] = (80, 110)
    enforce_ro_masks: bool = True
    forbid_missing_allow_widening: bool = True
    protect_empty_dirs: bool = True
    enforce_landlock_refer: bool = True
    pin_protected_ancestors: bool = True


@dataclass
class HardeningResult(_Record):
    """A rejected plan remains inspectable. Never install a plan with errors."""

    backend: Literal["sbpl", "bwrap", "landlock"]
    hardened_profile: Profile
    rendered_artifact: str | list[str] | dict[str, Any]
    diagnostics: list[HardeningDiagnostic] = field(default_factory=list)
    transforms_applied: list[str] = field(default_factory=list)
    idempotent_verified: bool = False

    @property
    def rejected(self) -> bool:
        return any(d.severity == "error" for d in self.diagnostics)


def absolute(path: PathLike, anchor: str | None = None) -> str:
    """N1. Resolve only relative to a supplied root, never the process cwd."""
    name = os.fspath(path)
    p = PurePosixPath(name)
    if not name or "\x00" in name or ".." in p.parts or p.root == "//":
        raise ValueError(f"Invalid policy path: {name!r}")
    if not p.is_absolute():
        if anchor is None:
            raise ValueError(f"Policy path needs an absolute anchor: {name!r}")
        p = PurePosixPath(absolute(anchor)) / p
    return str(p)


def covers(root: str, path: str) -> bool:
    return path == root or path.startswith(root.rstrip("/") + "/")


@dataclass(frozen=True)
class ProtectedPath:
    """Force exact, subtree or glob scope even for names containing metacharacters."""

    path: PathLike
    kind: Literal["literal", "subpath", "glob"] = "literal"


Selector = PathLike | ProtectedPath


def _expand(pattern: str) -> Iterable[str]:
    """Expand innermost finite choices, including products of choices."""
    choice = re.search(r"\{([^{}]*)\}", pattern)
    if not choice:
        if "{" in pattern or "}" in pattern:
            raise ValueError(f"Unbalanced brace choice: {pattern!r}")
        yield pattern
        return
    options = choice[1].split(",")
    if len(options) < 2 or "" in options or "/" in choice[1]:
        raise ValueError(f"Invalid brace choice: {choice[0]!r}")
    for value in options:
        yield from _expand(pattern[:choice.start()] + value + pattern[choice.end():])


def _component(segment: str) -> str:
    """Translate one component into the common SBPL/Python regex subset."""
    if "**" in segment:
        raise ValueError("Recursive ** must occupy a whole component")
    result = ""
    i = 0
    while i < len(segment):
        c = segment[i]
        if c == "*":
            result += "[^/]*"
        elif c == "?":
            result += "[^/]"
        elif c == "[":
            end = segment.find("]", i + 1)
            chars = segment[i + 1:end]
            negative = chars.startswith(("!", "^"))
            if negative:
                chars = chars[1:]
            if end < 0 or not chars or "[" in chars or "\\" in chars:
                raise ValueError(f"Invalid character class: {segment!r}")
            group = ("[^/" if negative else "[") + chars + "]"
            if re.fullmatch(group, "/"):
                raise ValueError("Character ranges cannot span the path separator")
            result += group
            i = end
        else:
            result += re.escape(c) if c in r"\.^$+()|{}]" else c
        i += 1
    return result


@dataclass(frozen=True)
class _Branch:
    origin: str
    path: str
    kind: str
    # A None entry represents a static prefix. Each other entry matches
    # the full prefix, including all lengths of a recursive component.
    prefixes: tuple[tuple[str, str | None], ...]

    @property
    def regex(self) -> str | None:
        return self.prefixes[-1][1] if self.prefixes else None

    def matches(self, path: str) -> bool:
        if self.kind == "subpath":
            return covers(self.path, path)
        if self.regex:
            return re.fullmatch(self.regex, path) is not None
        return self.path == path


def branches(paths: Iterable[Selector], anchor: str | None = None) -> Iterable[_Branch]:
    """N2. Derive target and ancestor predicates from the same expanded path."""
    for item in paths:
        if isinstance(item, ProtectedPath):
            name, kind = os.fspath(item.path), item.kind
        else:
            name = os.fspath(item)
            kind = "glob" if any(c in name for c in "*?[{") else "literal"
        if kind not in ("literal", "subpath", "glob"):
            raise ValueError(f"Unknown selector kind: {kind}")
        for expanded in _expand(name) if kind == "glob" else (name,):
            path = absolute(expanded, anchor)
            prefix = regex = ""
            dynamic = False
            prefixes = []
            # Relative patterns cannot turn metacharacters in the anchor into globs.
            fixed = len(PurePosixPath(anchor).parts) - 1 if anchor and not name.startswith("/") else 0
            for index, part in enumerate(PurePosixPath(path).parts[1:]):
                prefix += "/" + part
                if kind == "glob" and index >= fixed:
                    dynamic |= any(c in part for c in "*?[")
                    regex += "(/[^/]+)*" if part == "**" else "/" + _component(part)
                else:
                    regex += "/" + re.escape(part)
                expr = "^" + regex + "$" if dynamic else None
                if regex == "(/[^/]+)*":
                    expr = "^/([^/]+(/[^/]+)*)?$"
                prefixes.append((prefix, expr))
            yield _Branch(name, path, kind, tuple(prefixes))
