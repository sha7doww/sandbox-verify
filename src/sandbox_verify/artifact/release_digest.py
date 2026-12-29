"""Git-independent, content-addressed identity for the released source tree.

AUD-20 asks for a reproducible binding between a reported measurement and the
sources that produced it. A commit hash cannot provide one here: a severed
snapshot, a worktree cut from a branch and a history-free review archive all
carry either no history or a synthetic one, so a reproducibility check on them
reports only that the trunk hash is unavailable locally.

This module derives the identity from the content instead. It selects exactly
the files the anonymous export publishes, hashes their canonical release bytes,
sorts the per-file records by relative path and folds them into one aggregate
SHA-256. The aggregate therefore depends only on relative paths and canonical
bytes: the same sources yield the same digest on a branch, in a severed
snapshot directory and inside an unpacked archive, and the digest never records
where the tree happened to live. The pinned target manifest is hashed after
path scrubbing, so a local checkout location cannot perturb it either.

The environment fingerprint travels beside the digest and is deliberately
outside it. One source tree keeps a single identity across machines, while a
manifest can still state which interpreter and solver ran the suite.
"""

from __future__ import annotations

import hashlib
import json
import platform
import re
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import asdict, dataclass
from importlib import metadata
from pathlib import Path
from typing import Any

from .exporter import (
    DEFAULT_ALLOWLIST,
    _MANIFEST,
    _WITHHELD_TESTS,
    _walk,
)
from .exporter import sanitize_manifest as _sanitize_manifest

SCHEMA_VERSION = "sandbox-verify/source-tree-digest/1"
TARGETS_MANIFEST = "targets-manifest.json"
SHORT_DIGEST_LENGTH = 12

_HEX = re.compile(r"[0-9a-f]{64}")
# Versions are compared and printed verbatim, so keep them to inert characters.
_VERSION = re.compile(r"[0-9A-Za-z][0-9A-Za-z.+_-]{0,63}")


def _hex_digest(value: object, *, field: str) -> str:
    text = value if isinstance(value, str) else ""
    if not _HEX.fullmatch(text.strip().casefold()):
        raise ValueError(f"expected a 64-character hexadecimal {field}")
    return text.strip().casefold()


def _version_text(value: object) -> str | None:
    """Keep a recognizable version string, or nothing at all.

    A rejected value is dropped rather than echoed: the fingerprint is published
    and must never carry an interpreter path or other host detail.
    """
    return value if isinstance(value, str) and _VERSION.fullmatch(value) else None


def _distribution_version(name: str) -> str | None:
    try:
        return _version_text(metadata.version(name))
    except (metadata.PackageNotFoundError, ValueError, OSError):
        return None


def _count(value: object, *, field: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"expected a nonnegative {field}")
    return value


@dataclass(frozen=True)
class TreeFileEntry:
    """One selected file: its relative path and its canonical release bytes."""

    rel_path: str
    size_bytes: int
    sha256: str

    @property
    def line(self) -> str:
        """The record folded into the aggregate digest."""
        return f"{self.sha256}  {self.size_bytes}  {self.rel_path}"

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> TreeFileEntry:
        path = data["rel_path"] if isinstance(data["rel_path"], str) else ""
        # Reject anything that could not have come out of the walker: an
        # absolute path, a traversal, a foreign separator or an empty component.
        if (not path or "\\" in path or re.match(r"^[A-Za-z]:", path)
                or any(part in ("", ".", "..") for part in path.split("/"))):
            raise ValueError("expected a relative POSIX path")
        return cls(path, _count(data["size_bytes"], field="file size"),
                   _hex_digest(data["sha256"], field="file digest"))


@dataclass(frozen=True)
class EnvironmentFingerprint:
    """Interpreter and tool versions, with no path or host detail."""

    python_version: str
    z3_version: str | None
    pytest_version: str | None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> EnvironmentFingerprint:
        python = _version_text(data.get("python_version"))
        if python is None:
            raise ValueError("expected an interpreter version")
        return cls(python, _version_text(data.get("z3_version")),
                   _version_text(data.get("pytest_version")))

    @classmethod
    def capture(cls) -> EnvironmentFingerprint:
        return cls(_version_text(platform.python_version()) or "unknown",
                   _distribution_version("z3-solver"), _distribution_version("pytest"))


@dataclass(frozen=True)
class SourceTreeDigest:
    """The aggregate identity of one selection of release files."""

    schema_version: str
    aggregate_sha256: str
    file_count: int
    total_bytes: int
    targets_manifest_sha256: str | None
    environment: EnvironmentFingerprint
    entries: tuple[TreeFileEntry, ...]

    @property
    def short_digest(self) -> str:
        return self.aggregate_sha256[:SHORT_DIGEST_LENGTH]

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "aggregate_sha256": self.aggregate_sha256,
            "short_digest": self.short_digest,
            "file_count": self.file_count,
            "total_bytes": self.total_bytes,
            "targets_manifest_sha256": self.targets_manifest_sha256,
            "environment": self.environment.to_dict(),
            "entries": [entry.to_dict() for entry in self.entries],
        }

    def summary(self) -> dict[str, Any]:
        """The entry-free binding published in a manifest or a paper macro."""
        return {k: v for k, v in self.to_dict().items() if k != "entries"}

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, indent=2, allow_nan=False) + "\n"

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> SourceTreeDigest:
        entries = tuple(TreeFileEntry.from_dict(e) for e in data.get("entries", ()))
        pinned = data.get("targets_manifest_sha256")
        digest = cls(
            str(data["schema_version"]),
            _hex_digest(data["aggregate_sha256"], field="aggregate digest"),
            _count(data["file_count"], field="file count"),
            _count(data["total_bytes"], field="byte total"),
            None if pinned is None else _hex_digest(pinned, field="manifest digest"),
            EnvironmentFingerprint.from_dict(data["environment"]),
            entries,
        )
        if entries and (len(entries) != digest.file_count
                        or sum(e.size_bytes for e in entries) != digest.total_bytes
                        or aggregate_of(entries) != digest.aggregate_sha256):
            raise ValueError("source tree digest disagrees with its own entries")
        return digest


def aggregate_of(entries: Iterable[TreeFileEntry]) -> str:
    """Fold sorted per-file records into the one published digest."""
    ordered = sorted(entries, key=lambda e: e.rel_path)
    return hashlib.sha256("\n".join(e.line for e in ordered).encode("utf-8")).hexdigest()


def _selected(root: Path, patterns: tuple[str, ...]) -> Iterator[tuple[Path, str]]:
    """Yield exactly the files the export would publish under these patterns.

    Selection, denial and pruning come from the exporter itself, so a release
    and its digest can never disagree about what the release contains.
    """
    default_scope = patterns == DEFAULT_ALLOWLIST
    for path, name, reason in _walk(root, patterns):
        if reason is not None:
            continue
        # The export inventory is a sidecar of its own directory, and the
        # discovery suite stays outside the default review scope.
        if name.casefold() == _MANIFEST or (default_scope and name in _WITHHELD_TESTS):
            continue
        yield path, name


def compute_source_tree_digest(
    root: Path | str,
    *,
    allowlist: Iterable[str] | None = None,
    sanitize_manifest: bool = True,
) -> SourceTreeDigest:
    """Hash the canonical release bytes of one allowlisted source tree.

    Passing no allowlist uses the reconciled default release inventory. The
    pinned target manifest is hashed after path scrubbing unless that is
    switched off; an unparseable manifest keeps its literal bytes, since the
    export withholds it and reports the defect separately.
    """
    root = Path(root)
    if root.is_symlink() or not root.is_dir():
        raise ValueError("Expected a source directory")
    patterns = DEFAULT_ALLOWLIST if allowlist is None else tuple(allowlist)
    entries: list[TreeFileEntry] = []
    pinned: str | None = None
    for path, name in _selected(root.resolve(), patterns):
        data = path.read_bytes()
        if name == TARGETS_MANIFEST and sanitize_manifest:
            try:
                data = _sanitize_manifest(data)
            except ValueError:
                pass
        digest = hashlib.sha256(data).hexdigest()
        if name == TARGETS_MANIFEST:
            pinned = digest
        entries.append(TreeFileEntry(name, len(data), digest))
    entries.sort(key=lambda entry: entry.rel_path)
    return SourceTreeDigest(
        SCHEMA_VERSION, aggregate_of(entries), len(entries),
        sum(entry.size_bytes for entry in entries), pinned,
        EnvironmentFingerprint.capture(), tuple(entries),
    )


def verify_source_tree_digest(
    root: Path | str,
    expected_sha256: str,
    *,
    allowlist: Iterable[str] | None = None,
    sanitize_manifest: bool = True,
) -> tuple[bool, str]:
    """Recompute the identity of a tree and compare it with a published digest.

    The reason names only short digests and counts. It never reports a path, so
    a failed check is safe to print from a review script.
    """
    text = expected_sha256.strip().casefold() if isinstance(expected_sha256, str) else ""
    if not _HEX.fullmatch(text):
        return False, "expected a 64-character hexadecimal SHA-256 digest"
    try:
        digest = compute_source_tree_digest(
            root, allowlist=allowlist, sanitize_manifest=sanitize_manifest,
        )
    except (OSError, ValueError):
        return False, "could not read a source tree at the given location"
    if digest.aggregate_sha256 != text:
        return False, (f"source tree digest mismatch: expected {text[:SHORT_DIGEST_LENGTH]}, "
                       f"computed {digest.short_digest} over {digest.file_count} files")
    return True, ""
