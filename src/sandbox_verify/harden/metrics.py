"""Paired policy-model measurements. No backend or benchmark command is executed.

The built-in evaluator models canonical absolute paths, existing bind sources,
and renames to fresh names. Use a custom decision function for richer traces.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import PurePosixPath
import re
from typing import Callable, Iterable, Literal

from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter,
)

from .diagnostics import PathLike, Profile, _Record, absolute, covers


@dataclass(frozen=True)
class WorkspaceOperation:
    kind: Literal["read", "write", "create", "rename", "unlink", "metadata"]
    path: PathLike
    destination: PathLike | None = None
    is_dir: bool = False


@dataclass(frozen=True)
class UsabilityReport(_Record):
    benign_ops_total: int
    benign_ops_allowed_before: int
    benign_ops_allowed_after: int
    false_block_rate: float
    rule_count_before: int
    rule_count_after: int
    rule_overhead_ratio: float | None


def _matches(f: SBPLFilter, path: str, directory: bool) -> bool:
    if f.kind in ("require-any", "require-all", "require-not"):
        values = [_matches(child, path, directory) for child in f.children]
        if f.kind == "require-not":
            return not all(values)
        return any(values) if f.kind == "require-any" else all(values)
    values = f.values or ([f.value] if f.value is not None else [])
    if not values:
        raise ValueError(f"Unresolved filter: {f.kind}")
    if f.kind in ("literal", "path"):
        return path in values
    if f.kind == "subpath":
        return any(covers(base, path) for base in values)
    if f.kind == "regex":
        return any(re.search(expr, path) is not None for expr in values)
    if f.kind == "vnode-type" and f.value == "DIRECTORY":
        return directory
    raise ValueError(f"Unsupported benchmark filter: {f.kind}")


def _sbpl(profile: ParsedSBPLProfile, kind: str, path: str, directory: bool) -> bool:
    if profile.imports or profile.extra_forms:
        raise ValueError("Expand opaque SBPL forms before evaluation")
    operation = {
        "read": "file-read-data", "metadata": "file-read-metadata",
        "write": "file-write-data", "create": "file-write-create",
        "unlink": "file-write-unlink",
    }[kind]
    allowed = profile.default_action == "allow"
    for rule in profile.rules:
        if not any(op == operation or (op.endswith("*") and operation.startswith(op[:-1]))
                   for op in rule.operations):
            continue
        if rule.condition is not None:
            raise ValueError("Resolve SBPL conditions before evaluation")
        if not rule.filters or any(_matches(f, path, directory) for f in rule.filters):
            allowed = rule.action == "allow"
    return allowed


def _bwrap(profile: ParsedBwrapProfile, kind: str, path: str) -> bool:
    active = None
    for m in profile.mounts:
        dest = absolute(m.dest)
        if not covers(dest, path) or m.op in ("--dir", "--chmod"):
            continue
        if m.op == "--symlink":
            raise ValueError("Resolve mount symlinks before evaluation")
        if m.op == "--remount-ro" and active and absolute(active.dest) != dest:
            continue
        active = m
    if active is None:
        return False
    if kind in ("read", "metadata"):
        return True
    if kind == "unlink" and path == absolute(active.dest):
        return False
    return not active.is_readonly


def _landlock(profile: ExtractedLandlockProfile, right: AccessFs, path: str) -> bool:
    if not profile.enforced or profile.fatal_error:
        raise ValueError("Cannot measure an unavailable Landlock layer")
    if right == AccessFs.NONE:
        return True
    if not profile.handled_access & right:
        return right != AccessFs.REFER
    return any(
        r.access & right and (
            covers(absolute(r.resolved_path), path) if r.target_kind == "directory"
            else absolute(r.resolved_path) == path
        ) for r in profile.rules
    )


def operation_allowed(profile: Profile, operation: WorkspaceOperation) -> bool:
    """Evaluate an operation, including both binding changes of a rename."""
    path = absolute(operation.path)
    kind, directory = operation.kind, operation.is_dir
    if kind == "rename":
        if operation.destination is None:
            raise ValueError("A rename requires a destination")
        dest = absolute(operation.destination)
        parents = {str(PurePosixPath(p).parent) for p in (path, dest)}
        if isinstance(profile, ExtractedLandlockProfile) and len(parents) > 1:
            if not all(_landlock(profile, AccessFs.REFER, parent) for parent in parents):
                return False
        return (operation_allowed(profile, WorkspaceOperation("unlink", path, is_dir=directory))
                and operation_allowed(profile, WorkspaceOperation("create", dest, is_dir=directory)))
    if kind not in ("read", "write", "create", "unlink", "metadata"):
        raise ValueError(f"Unknown operation: {kind}")
    if isinstance(profile, ParsedSBPLProfile):
        return _sbpl(profile, kind, path, directory)
    if isinstance(profile, ParsedBwrapProfile):
        return _bwrap(profile, kind, path)
    right = {
        "read": AccessFs.READ_DIR if directory else AccessFs.READ_FILE,
        "metadata": AccessFs.NONE,
        "write": AccessFs.WRITE_FILE,
        "create": AccessFs.MAKE_DIR if directory else AccessFs.MAKE_REG,
        "unlink": AccessFs.REMOVE_DIR if directory else AccessFs.REMOVE_FILE,
    }[kind]
    if kind in ("create", "unlink"):
        path = str(PurePosixPath(path).parent)
    return _landlock(profile, right, path)


def _count(profile: Profile) -> int:
    return len(profile.mounts if isinstance(profile, ParsedBwrapProfile) else profile.rules)


def evaluate_usability(
    before: Profile,
    after: Profile,
    operations: Iterable[WorkspaceOperation],
    *,
    allows: Callable[[Profile, WorkspaceOperation], bool] = operation_allowed,
) -> UsabilityReport:
    """False blocks are losses among previously allowed operations.

    Empty eligibility gives rate zero. Relative rule growth is (after-before)
    divided by before, or null for an empty baseline.
    """
    if type(before) is not type(after):
        raise ValueError("Paired measurements require the same backend")
    total = old = new = lost = 0
    for operation in operations:
        prior, current = allows(before, operation), allows(after, operation)
        total += 1
        old += int(prior)
        new += int(current)
        lost += int(prior and not current)
    a, b = _count(before), _count(after)
    return UsabilityReport(total, old, new, lost / old if old else 0.0, a, b,
                           (b - a) / a if a else None)
