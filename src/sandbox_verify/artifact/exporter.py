"""Build a history-free export from a local, stationary source tree.

Paths are relative to the source. An allowlist entry is either an exact
filename or a directory followed by /**. Denials always take precedence.
An excluded directory counts once, without enumerating its contents.
"""

from __future__ import annotations

import gzip
import hashlib
import io
import json
import re
import tarfile
from collections.abc import Iterable, Iterator
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:  # Imported lazily at export time; release_digest imports this module.
    from .release_digest import EnvironmentFingerprint

DEFAULT_ALLOWLIST = (
    "pyproject.toml",
    "src/sandbox_verify/**",
    # Review top-level suites individually. New drafts must not silently
    # enter a release merely by appearing next to a reviewed test.
    "tests/unit/**",
    "tests/test_adversarial_audit.py",
    "tests/test_artifact.py",
    "tests/test_ast_ir_translation_validation.py",
    "tests/test_aud05_evidence_channel.py",
    "tests/test_auto_loop.py",
    "tests/test_auto_loop_real_compilers.py",
    "tests/test_completeness_lemmas.py",
    "tests/test_corpus_scale.py",
    "tests/test_eval.py",
    "tests/test_exhibits.py",
    "tests/test_extractors.py",
    "tests/test_harden.py",
    "tests/test_ir_landlock_parity.py",
    "tests/test_oracle.py",
    "tests/test_oracle_live_harness.py",
    "tests/test_oss_eval.py",
    "tests/test_real_upstream_compilers.py",
    "tests/test_release_binding.py",
    "tests/test_scale_eval.py",
    "tests/test_smt_verify.py",
    "tests/test_stage2_adversarial_audit.py",
    "tests/test_verifier.py",
    # Name each released document for the same reason. A document enters the
    # anonymous inventory only after it has been read for identity, host paths
    # and undisclosed finding detail.
    "docs/core-calculus.md",
    "docs/formal-semantics.md",
    "docs/backend-semantics.md",
    "docs/audit-catalog.md",
    "docs/openshell-prover-analysis.md",
    "docs/formal-verification-summary.md",
    "docs/wave4-adversarial-audit.md",
    "docs/stage2-adversarial-audit.md",
    "docs/paper-backbone.md",
    "docs/audit/wave4-soundness-audit.md",
    "oss-corpus-manifest.json",
    "targets-manifest.json",
)
# Reviewed and deliberately kept out of the default inventory, with the reason
# recorded so the decision reads as an inventory entry rather than an omission.
# Absence from the allowlist above is what withholds them. The names _DENIED
# also covers are refused outright, wherever in a tree they appear; the three
# documents and the evidence ledger are withheld by the inventory alone.
WITHHELD_FROM_RELEASE = {
    "docs/audit/findings-deep-audit.md": "undisclosed vendor finding detail",
    "docs/related-work.md": "quotes a conference URL whose path reads as a host path",
    "docs/audit/related-work-and-catalog-audit.md": "quotes host-path search patterns verbatim",
    "STATE.md": "private research log",
    "CLAUDE.md": "private operating instructions",
    "notes": "private drafts",
    "runs": "raw measurement scratch space",
    "targets": "vendored upstream checkouts",
    "evidence": "internal ledger locks and drafts",
    "oracle/pocs": "proof-of-concept exploits held for coordinated disclosure",
}
# Retain preflight checks for newly added tests, without granting permission
# to publish them. The discovery suite is outside the anonymous review scope.
_DEFAULT_PREFLIGHT = (*DEFAULT_ALLOWLIST, "tests/**")
_WITHHELD_TESTS = {"tests/test_e2e_discovery.py"}
_MANIFEST = "export-manifest.json"
_DENIED = {
    "state.md", "claude.md", "notes", "runs", "targets", ".venv", "__pycache__",
    ".pytest_cache", ".env", "credentials.json", ".ssh", ".config", ".ds_store",
}
_HOME_PREFIX = r"/(?:users|home)/"
_TEMP_PREFIX = r"/private/var/folders[/]"
_DRIVE_PREFIX = r"[a-z]:([\\/]+)users[\\/]+"
_MACHINE = re.compile("|".join((_HOME_PREFIX, _TEMP_PREFIX, _DRIVE_PREFIX)), re.I)
_SECRET = re.compile(
    r"\bsk-(?:live-|[a-zA-Z0-9_-]{6,})|\bAKIA[A-Z0-9]{16}|\bBEGIN (?:[A-Z]+ )*PRIVATE KEY\b"
    r"|\bgh[pousr]_[a-zA-Z0-9]{20,}"
)
_GIT = re.compile(r"(?m)^gitdir:\s*\S")


@dataclass(frozen=True)
class ExportFile:
    path: str
    size_bytes: int
    sha256: str


@dataclass(frozen=True)
class HygieneFinding:
    """Never echo the matching text, regex, link target or host location."""

    path: str
    kind: str
    line: int | None = None


@dataclass(frozen=True)
class ExportManifest:
    """The inventory of one export, bound to the content it was taken from.

    aggregate_tree_sha256 identifies the selected source tree itself and is
    reproducible without any history, so a severed snapshot and an unpacked
    review archive report the same value. It covers the canonical source bytes,
    which is what a reviewer rechecks; an export that rewrites paths outside the
    pinned manifest therefore still names the tree it came from.
    """

    export_files: tuple[ExportFile, ...]
    hygiene_findings: tuple[HygieneFinding, ...]
    excluded_count: int
    aggregate_tree_sha256: str | None = None
    environment: EnvironmentFingerprint | None = None

    @property
    def passed(self) -> bool:
        return not self.hygiene_findings

    def to_dict(self) -> dict:
        return {
            "export_files": [asdict(f) for f in self.export_files],
            "hygiene_findings": [asdict(f) for f in self.hygiene_findings],
            "excluded_count": self.excluded_count,
            "passed": self.passed,
            "aggregate_tree_sha256": self.aggregate_tree_sha256,
            "environment": None if self.environment is None else self.environment.to_dict(),
        }

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, indent=2) + "\n"


def _denial(name: str) -> str | None:
    # Also reject foreign separators so the archive has the same hierarchy
    # when unpacked on a different platform.
    parts = name.casefold().split("/")
    if any(p.startswith(".git") for p in parts):
        return "git_metadata"
    if ("\\" in name or any(p in _DENIED or p.startswith(".env.") for p in parts)
            or "/oracle/pocs/" in "/" + name.casefold() + "/"
            or name.casefold().endswith((".pyc", ".pyo"))):
        return "denied"
    return None


def _allowed(name: str, patterns: tuple[str, ...]) -> bool:
    return any(p == "**" or p == name or (p.endswith("/**") and name.startswith(p[:-2]))
               for p in patterns)


def _walk(
    root: Path, patterns: tuple[str, ...], *, skip: Path | None = None,
) -> Iterator[tuple[Path, str, str | None]]:
    """Prune before descending. Never traverse directory links or denied trees."""
    pending = [root]
    while pending:
        for path in sorted(pending.pop().iterdir()):
            if path == skip:
                continue
            name = path.relative_to(root).as_posix()
            reason = _denial(name)
            selected = _allowed(name, patterns)
            parent = any(p.startswith(name + "/") for p in patterns)
            if reason is None:
                if not (selected or parent):
                    reason = "unlisted"
                elif path.is_symlink():
                    reason = "symlink"
                elif path.is_dir():
                    pending.append(path)
                    continue
                elif not selected:
                    reason = "unlisted"
                elif not path.is_file():
                    reason = "non_regular"
            yield path, name, reason


class HygieneScanner:
    """Scan both relative filenames and UTF-8 text, without following links."""

    def __init__(
        self, deny_patterns: Iterable[str] = (), *,
        extra_host_prefixes: Iterable[str] | None = None,
    ):
        prefixes = tuple(extra_host_prefixes or ())
        if any(not isinstance(p, str) or not p for p in prefixes):
            raise ValueError("host prefixes must be nonempty strings")
        self.patterns = (
            ("machine_path", _MACHINE), ("secret", _SECRET), ("git_metadata", _GIT),
            *(("machine_path", re.compile(re.escape(p), re.I)) for p in prefixes),
            *(("forbidden_identifier", re.compile(p)) for p in deny_patterns),
        )

    def _name_findings(self, name: str) -> list[HygieneFinding]:
        # Anchored identifier patterns can target a basename or a directory.
        names = (name, *name.split("/")) if "/" in name else (name,)
        return [
            HygieneFinding("<redacted>", kind)
            for kind, pattern in self.patterns if any(pattern.search(part) for part in names)
        ]

    def scan_file(self, name: str, data: bytes) -> list[HygieneFinding]:
        findings = self._name_findings(name)
        safe_name = "<redacted>" if findings else name
        if reason := _denial(name):
            return [*findings, HygieneFinding(safe_name, reason)]
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            return [*findings, HygieneFinding(safe_name, "non_text")]
        if "\0" in text:
            return [*findings, HygieneFinding(safe_name, "non_text")]
        for kind, pattern in self.patterns:
            line, start = 1, 0
            for match in pattern.finditer(text):
                line += text.count("\n", start, match.start())
                start = match.start()
                findings.append(HygieneFinding(safe_name, kind, line))
        return findings

    def issue(self, name: str, kind: str, line: int | None = None) -> HygieneFinding:
        if self._name_findings(name):
            name = "<redacted>"
        return HygieneFinding(name, kind, line)

    def scan(self, root: Path | str) -> tuple[HygieneFinding, ...]:
        root = Path(root)
        if root.is_symlink():
            return (HygieneFinding(".", "symlink"),)
        findings = []
        for path, name, reason in _walk(root, ("**",)):
            if reason:
                findings.append(self.issue(name, reason))
            else:
                findings.extend(self.scan_file(name, path.read_bytes()))
        return _ordered(findings)


def _ordered(findings: Iterable[HygieneFinding]) -> tuple[HygieneFinding, ...]:
    return tuple(sorted(set(findings), key=lambda f: (f.path, f.line or 0, f.kind)))


def sanitize_manifest(data: bytes) -> bytes:
    """Parameterize absolute JSON values and keys, preserving pins and aliasing."""
    replacements = {}

    def sanitize(value):
        if isinstance(value, dict):
            cleaned = {sanitize(key): sanitize(value[key]) for key in sorted(value)}
            if len(cleaned) != len(value):
                raise ValueError("Sanitized manifest key collision")
            return cleaned
        if isinstance(value, list):
            return [sanitize(item) for item in value]
        if isinstance(value, str):
            if re.match(r"^(?:/|[A-Za-z]:[\\/]|\\\\|file://|~/)", value):
                return replacements.setdefault(value, "${LOCAL_PATH_%d}" % (len(replacements) + 1))
            return _sanitize_text(value)
        return value

    result = sanitize(json.loads(data))
    return (json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True, allow_nan=False)
            + "\n").encode()


def _sanitize_text(text: str) -> str:
    """Replace home prefixes and the opaque host-specific temporary directory."""
    component = r"[^/\\\s\"'<>]+"
    text = re.sub(_TEMP_PREFIX + component + "/" + component, "/workspace/tmp", text, flags=re.I)
    text = re.sub(_HOME_PREFIX + component, "/workspace", text, flags=re.I)
    return re.sub(_DRIVE_PREFIX + component, r"C:\1workspace", text, flags=re.I)


def _archive(root: Path, files: tuple[ExportFile, ...], destination: Path) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", mtime=0,
    ) as zipped, tarfile.open(fileobj=zipped, mode="w") as archive:
        for entry in files:
            data = (root / entry.path).read_bytes()
            if hashlib.sha256(data).hexdigest() != entry.sha256:
                raise ValueError("Export changed after hygiene scan")
            info = tarfile.TarInfo(entry.path)
            info.size = len(data)
            info.mtime = info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mode = 0o644
            archive.addfile(info, io.BytesIO(data))


def export_artifact(
    source: Path | str,
    out_dir: Path | str,
    *,
    tarball: Path | str | None = None,
    deny_patterns: Iterable[str] = (),
    allowlist: Iterable[str] = DEFAULT_ALLOWLIST,
    sanitize_paths: bool = False,
    required_files: Iterable[str] | None = None,
    extra_host_prefixes: Iterable[str] | None = None,
) -> ExportManifest:
    """Export only inspected files to a fresh directory and write its inventory.

    The pinned manifest is always sanitized. Rewriting source text requires
    explicit opt-in. Findings withhold the affected files and the entire tarball.
    The inventory is a sidecar and is never a member of its own file list.
    Required names are exact relative paths and never expand the allowlist.
    Additional host prefixes are literal strings, supplied privately at export.
    The inventory also records the content-addressed digest of the selected
    source tree and the interpreter and solver versions that read it.
    """
    # Deferred: release_digest reuses this module's selection and denial rules.
    from .release_digest import compute_source_tree_digest

    scanner = HygieneScanner(deny_patterns, extra_host_prefixes=extra_host_prefixes)
    patterns = tuple(allowlist)
    default_scope = patterns == DEFAULT_ALLOWLIST
    preflight = _DEFAULT_PREFLIGHT if default_scope else patterns
    required = set(required_files or ())
    for name in required:
        if (not isinstance(name, str) or "\\" in name or "\0" in name
                or re.match(r"^[a-zA-Z]:", name)
                or any(part in ("", ".", "..") for part in name.split("/"))):
            raise ValueError("expected a relative required file path")
    source, out_dir = Path(source), Path(out_dir)
    if source.is_symlink() or not source.is_dir() or out_dir.is_symlink():
        raise ValueError("Expected a source directory and a fresh export directory")
    source, out_dir = source.resolve(), out_dir.resolve()
    if source == out_dir or (out_dir.exists() and any(out_dir.iterdir())):
        raise ValueError("Export directory must be empty and distinct from the source")
    # Take the content identity before writing anything, so a destination
    # nested in the source cannot contribute to the digest of the source.
    digest = compute_source_tree_digest(source, allowlist=patterns)
    out_dir.mkdir(parents=True, exist_ok=True)
    files = []
    findings = []
    excluded = 0
    for path, name, reason in _walk(source, preflight, skip=out_dir):
        if name.casefold() == _MANIFEST or (default_scope and name in _WITHHELD_TESTS):
            excluded += 1
            continue
        if reason:
            excluded += 1
            if reason not in ("unlisted", "denied", "git_metadata"):
                findings.append(scanner.issue(name, reason))
            continue
        data = path.read_bytes()
        if name == "targets-manifest.json":
            try:
                data = sanitize_manifest(data)
            except ValueError:
                findings.append(scanner.issue(name, "invalid_manifest"))
                excluded += 1
                continue
        elif sanitize_paths:
            try:
                data = _sanitize_text(data.decode("utf-8")).encode()
            except UnicodeDecodeError:
                pass  # scan_file will withhold this input.
        issues = scanner.scan_file(name, data)
        if issues or not _allowed(name, patterns):
            excluded += 1
            findings.extend(issues)
            continue
        if _denial(name):
            raise ValueError("Refusing to copy a non-exportable path")
        dest = out_dir / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as output:
            output.write(data)
        files.append(ExportFile(name, len(data), hashlib.sha256(data).hexdigest()))

    missing = required.difference(f.path for f in files)
    findings.extend(scanner.issue(name, "missing_required_file") for name in missing)
    manifest = ExportManifest(
        tuple(sorted(files, key=lambda f: f.path)), _ordered(findings), excluded,
        digest.aggregate_sha256, digest.environment,
    )
    with (out_dir / _MANIFEST).open("x", encoding="utf-8", newline="\n") as output:
        output.write(manifest.to_json())
    if tarball is not None and manifest.passed:
        _archive(out_dir, manifest.export_files, Path(tarball))
    return manifest


export_anonymous_artifact = export_artifact
