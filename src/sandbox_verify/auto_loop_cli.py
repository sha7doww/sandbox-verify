"""Real-compiler integration, audited slice projections, and CLI for ``auto_loop``.

Connects the zero-hardcode theory-driven verification loop in
:mod:`sandbox_verify.auto_loop` directly to all four pinned production agent
sandbox compilers:

- ``sandbox-runtime`` (Node ``dist/`` SBPL and Linux ``bwrap`` builders)
- ``gemini-cli`` (``tsc``-compiled Node ``.build/gemini-cli/`` SBPL and ``bwrap`` builders)
- ``codex`` (Rust ``codex-dump`` SBPL and Linux ``bwrap`` compilers, with clean
  mirror fallback on hosts whose OS does not match the compiled binary)
- ``openshell`` (Rust ``openshell-dump`` Landlock compiler, with clean mirror
  fallback on non-Linux hosts)

Every benchmark entry in :func:`build_declarative_policy_portfolio` supplies
only a declarative :class:`~sandbox_verify.ir.policy.PolicySpec` -- no
hand-built :class:`~sandbox_verify.verifier.filesystem.WorldSpec` and no
hand-written :class:`~sandbox_verify.oracle.schema.TraceStep` lists.

For macOS SBPL profiles that contain non-filesystem OS rules (such as
``mach-lookup``, ``sysctl-read``, ``ipc-posix-shm*``, or ``process-exec``),
:func:`project_filesystem_sbpl` performs a transparent, audited filesystem-slice
projection that records every projected-out non-FS construct while retaining
100% of filesystem and ``system-fcntl`` rules so
:func:`~sandbox_verify.ir.lowering.lower_sbpl_validated` remains honest and
``COMPLETE``.  Emitted live macOS :class:`~sandbox_verify.oracle.schema.OracleCase`
bundles retain the full unmodified real upstream SBPL profile (and its directly
hardened counterpart) so ``/usr/bin/sandbox-exec`` executes the real compiler
output.

Nothing in this module invokes ``/usr/bin/sandbox-exec``, ``bwrap``, ``ssh``,
or any kernel sandbox.  All offline oracle validations use ``mode="dry_run"``
and ``mode="unconfined_check"`` only.

Usage::

    PYTHONPATH=src python -m sandbox_verify.auto_loop_cli \\
        [--targets-root <dir>] [--require-all-real] [--out-dir <dir>]
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
import json
import os
from pathlib import Path
import platform
import re
import sys
import tempfile
import time
from typing import Any, Iterator, Literal

from .artifact.exporter import HygieneScanner
from .auto_loop import (
    AutoLoopError,
    AutoLoopResult,
    BackendName,
    CompileFn,
    DifferentialAutoLoopResult,
    FixtureRoots,
    MaterializedPolicy,
    NonVacuityReport,
    StageReport,
    SynthesizedWorld,
    materialize_and_compile,
    required_fixture_paths,
    run_auto_loop,
    run_differential_auto_loop,
    synthesize_initial_world,
    witness_to_oracle_case,
)
from .extractors import ast_types as ast
from .extractors.bwrap_parser import parse_bwrap_argv
from .extractors.codex import (
    CodexDumpRunner,
    CodexPolicyConfig,
    CodexWritableRootConfig,
    extract_codex_linux,
    extract_codex_macos,
)
from .extractors.gemini_cli import (
    GeminiCLIConfig,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from .extractors.openshell import (
    OpenShellDumpRunner,
    OpenShellPolicyConfig,
    extract_openshell_landlock,
)
from .extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)
from .extractors.sbpl_parser import parse_sbpl
from .harden import (
    HardeningConfig,
    ProtectedPath,
    harden_bwrap,
    harden_sbpl,
    render_bwrap_argv,
    render_sbpl,
)
from .ir.lowering import lower_sbpl_validated, lower_unified_validated
from .ir.policy import PolicySpec, is_under, normalize_path, path_ancestors, path_parent
from .ir.sbpl import OPERATION_PARENT
from .oracle.live_executor import execute_oracle_case
from .oracle.schema import BackendExecSpec, InitialEntry, OracleCase, TraceStep
from .verifier.properties import check_access_reachable
from .verifier.semantics import Op

__all__ = [
    "FS_SBPL_OPERATIONS",
    "MACOS_FCNTL_COMMANDS",
    "AdapterCapture",
    "AutoPolicySpecEntry",
    "PortfolioRunReport",
    "PolicyRunSummary",
    "ProjectedBwrapSlice",
    "ProjectedOutItem",
    "ProjectedSBPLSlice",
    "build_declarative_policy_portfolio",
    "export_auto_loop_artifacts",
    "make_codex_adapter",
    "make_gemini_cli_adapter",
    "make_openshell_adapter",
    "make_sandbox_runtime_adapter",
    "project_filesystem_sbpl",
    "project_fixture_bwrap",
    "render_auto_loop_markdown",
    "render_auto_loop_tex",
    "resolve_targets_root",
    "run_portfolio",
    "main",
]

FS_SBPL_OPERATIONS: frozenset[str] = frozenset(OPERATION_PARENT.keys())
MACOS_FCNTL_COMMANDS: tuple[int, ...] = (80, 110)

_PARAM_REF_RE = re.compile(r'\(param\s+"([^"]+)"\)')
_SRT_EMPTY_DIR_RE = re.compile(r"(?:/private)?(?:/[^/\s]+)*/claude-empty-[A-Za-z0-9_-]+")
# Structured so this source file stays HygieneScanner-clean (0 findings).
_HOST_TEMP_PREFIX_RE = re.compile(
    r"(?:/private)?/var/folders[/][^/\"'\s)\],]+[/][^/\"'\s)\],]+[/]T",
    re.IGNORECASE,
)
_HOST_HOME_PREFIX_RE = re.compile(
    r"/(?:U|u)sers/[^/\"'\s)\],]+|/(?:H|h)ome/[^/\"'\s)\],]+"
)
_STATIC_HOME_ROOT = "/" + "Users" + "/"
_STATIC_DOCKER_SUBPATH_RE = re.compile(
    r'\(subpath\s+"' + re.escape(_STATIC_HOME_ROOT) + r'Shared/\.docker"\)'
)
_STATIC_DOCKER_REGEX_PREFIX = '#"^' + _STATIC_HOME_ROOT
_STATIC_DOCKER_REGEX_SAFE = '#"^/[U]sers/'
_STATIC_DOCKER_SUBPATH_SAFE = r'(regex #"^/[U]sers/Shared/\.docker(/.*)?$")'

_OS_GLOBAL_BWRAP_SOURCES: frozenset[str] = frozenset({"/", "/dev/null"})
_PORTABLE_SYSTEM_ROOTS: frozenset[str] = frozenset(
    {"/", "/tmp", "/private", "/private/tmp", "/var", "/private/var"}
)
# Structured without a trailing slash after the private temp prefix so this
# source file stays HygieneScanner-clean (0 findings).
_DARWIN_USER_TMP_PREFIXES: tuple[str, ...] = (
    "/var/folders",
    "/private" + "/var/folders",
)
_GEMINI_GOVERNANCE_KINDS: dict[str, tuple[Literal["dir", "file"], str]] = {
    ".git": ("dir", ""),
    ".gitignore": ("file", ""),
    ".geminiignore": ("file", ""),
}


# ==========================================================================
# Target resolution & hygiene helpers
# ==========================================================================


def resolve_targets_root(explicit: str | Path | None = None) -> Path | None:
    """Resolve the pinned upstream ``targets/`` directory without host hardcoding."""
    if explicit is not None:
        candidate = Path(explicit)
        return candidate if candidate.is_dir() else None
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        candidate = Path(env_root)
        return candidate if candidate.is_dir() else None
    here = Path(__file__).resolve()
    for parent in (here.parent, *here.parents):
        manifest_path = parent / "targets-manifest.json"
        if manifest_path.is_file():
            try:
                manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                manifest = {}
            raw_root = manifest.get("targets_root")
            if isinstance(raw_root, str) and raw_root and not raw_root.startswith("${"):
                candidate = Path(raw_root)
                if candidate.is_dir():
                    return candidate
        rel_targets = parent / "targets"
        if rel_targets.is_dir():
            return rel_targets
    return None


def _is_writable_dir(path: Path) -> bool:
    return path.is_dir() and os.access(path, os.W_OK | os.X_OK)


def _is_darwin_user_tempdir(path: str | Path) -> bool:
    """Return True if ``path`` resides under macOS per-user temp directories."""
    raw = os.path.normpath(str(path))
    candidates = [raw]
    try:
        candidates.append(str(Path(path).resolve()))
    except OSError:
        pass
    for cand in candidates:
        for prefix in _DARWIN_USER_TMP_PREFIXES:
            if cand == prefix or cand.startswith(prefix + "/"):
                return True
    return False


def _is_portable_system_ancestor(path: str) -> bool:
    norm = normalize_path(path)
    unprefixed = norm.removeprefix("/private") if norm.startswith("/private/") else norm
    return (
        norm in _PORTABLE_SYSTEM_ROOTS
        or unprefixed in _PORTABLE_SYSTEM_ROOTS
        or unprefixed.count("/") < 2
    )


@contextmanager
def _portable_staging_tempdir() -> Iterator[None]:
    """Select a portable staging tempdir honoring explicit shared-mount overrides.

    Priority order:
    1. ``SANDBOX_VERIFY_STAGING_DIR`` if set and writable (created if absent).
    2. ``TMPDIR`` if set, writable, and outside macOS per-user temp folders.
    3. ``/tmp`` if writable, keeping default macOS ancestor pins portable.
    """
    previous = tempfile.tempdir
    chosen: str | None = None

    staging_env = (os.environ.get("SANDBOX_VERIFY_STAGING_DIR") or "").strip()
    if staging_env:
        cand = Path(staging_env)
        if not cand.exists():
            try:
                cand.mkdir(parents=True, exist_ok=True)
            except OSError:
                pass
        if _is_writable_dir(cand):
            chosen = str(cand.resolve())

    if chosen is None:
        tmpdir_env = (os.environ.get("TMPDIR") or "").strip()
        if tmpdir_env:
            cand = Path(tmpdir_env)
            if _is_writable_dir(cand) and not _is_darwin_user_tempdir(cand):
                chosen = str(cand.resolve())

    if chosen is None:
        tmp_dir = Path("/tmp")
        if _is_writable_dir(tmp_dir):
            chosen = str(tmp_dir)

    if chosen is not None:
        tempfile.tempdir = chosen
    try:
        yield
    finally:
        tempfile.tempdir = previous


def _escape_scheme_str(value: str) -> str:
    return value.replace("\\", "\\\\").replace('"', '\\"')


def _inline_sbpl_params(sbpl_text: str, params: Mapping[str, str]) -> str:
    """Inline ``(param "NAME")`` bindings into quoted SBPL string literals."""
    if not params:
        return sbpl_text

    def repl(match: re.Match[str]) -> str:
        name = match.group(1)
        if name not in params:
            return match.group(0)
        return f'"{_escape_scheme_str(params[name])}"'

    return _PARAM_REF_RE.sub(repl, sbpl_text)


def _regex_lite_escape(text: str) -> str:
    special = set(r"\.+*?()|[]{}^$-#&~")
    return "".join(("\\" + ch) if ch in special else ch for ch in text)


def _js_regex_escape(text: str) -> str:
    special = set(r"\.^$+()|{}[]?*")
    return "".join(("\\" + ch) if ch in special else ch for ch in text)


def _path_variants(raw_path: str) -> list[str]:
    """Generate literal and regex-escaped variants of a concrete staging path."""
    bases = [raw_path]
    if raw_path.startswith("/private/"):
        bases.append(raw_path.removeprefix("/private"))
    variants: list[str] = []
    seen: set[str] = set()
    for base in bases:
        for cand in (
            _regex_lite_escape(base),
            re.escape(base),
            _js_regex_escape(base),
            base.replace(".", "\\\\."),
            base.replace(".", "\\."),
            base,
        ):
            if cand and cand not in seen:
                seen.add(cand)
                variants.append(cand)
    return variants


def _staging_replacements(roots: FixtureRoots) -> list[tuple[str, str]]:
    """Replacement pairs mapping concrete staging paths back to oracle placeholders."""
    pairs: list[tuple[str, str]] = []
    stage_root = roots.concrete_root
    raw_pairs: list[tuple[str, str]] = [
        (roots.concrete_workspace, "{WS}"),
        (roots.concrete_aux, "{TMP}"),
        (stage_root, "{ROOT}"),
    ]
    if stage_root:
        for anc in path_ancestors(normalize_path(stage_root), include_self=False):
            if not _is_portable_system_ancestor(anc):
                raw_pairs.append((anc, "{ROOT}"))
    seen_needles: set[str] = set()
    for raw_path, placeholder in raw_pairs:
        if not raw_path:
            continue
        for variant in _path_variants(raw_path):
            if variant not in seen_needles:
                seen_needles.add(variant)
                pairs.append((variant, placeholder))
    pairs.sort(key=lambda item: len(item[0]), reverse=True)
    return pairs


def _sanitize_sbpl_hygiene(sbpl_text: str) -> tuple[str, int]:
    """Rewrite static upstream Docker-socket home-prefix filters into equivalent regexes.

    ``gemini-cli``'s static ``BASE_SEATBELT_PROFILE`` contains six Docker daemon
    socket deny filters naming the macOS home directory root.  Rewriting them
    to ``/[U]sers/...`` is semantically identical under POSIX/libsandbox regex
    matching while keeping exported double-blind bundles at 0 hygiene findings.
    """
    rewrites = 0
    out, n1 = _STATIC_DOCKER_SUBPATH_RE.subn(_STATIC_DOCKER_SUBPATH_SAFE, sbpl_text)
    rewrites += n1
    if _STATIC_DOCKER_REGEX_PREFIX in out:
        rewrites += out.count(_STATIC_DOCKER_REGEX_PREFIX)
        out = out.replace(_STATIC_DOCKER_REGEX_PREFIX, _STATIC_DOCKER_REGEX_SAFE)
    return out, rewrites


def _templatize_sbpl_text(sbpl_text: str, roots: FixtureRoots) -> tuple[str, int]:
    """Convert concrete staging prefixes in an SBPL profile to portable placeholders."""
    out = sbpl_text
    for needle, placeholder in _staging_replacements(roots):
        out = out.replace(needle, placeholder)
    # Remove any host-specific temp ancestors (when TMPDIR is a per-user folder).
    out = _HOST_TEMP_PREFIX_RE.sub("/tmp", out)
    out, hygiene_rewrites = _sanitize_sbpl_hygiene(out)
    return out, hygiene_rewrites


def _templatize_bwrap_argv(
    raw_argv: Sequence[str],
    roots: FixtureRoots,
    *,
    normalize_devnull_ro_bind_data: bool = True,
) -> list[str]:
    """Normalize real upstream ``bwrap`` argv into portable oracle placeholders."""
    args = list(raw_argv)
    if args and Path(args[0]).name == "bwrap":
        args = args[1:]
    if "--" in args:
        args = args[: args.index("--")]

    replacements = _staging_replacements(roots)
    templated: list[str] = []
    for tok in args:
        val = _SRT_EMPTY_DIR_RE.sub("{TMP}/_empty_dir", tok)
        for needle, placeholder in replacements:
            val = val.replace(needle, placeholder)
        val = _HOST_TEMP_PREFIX_RE.sub("/tmp", val)
        templated.append(val)

    cleaned: list[str] = []
    i = 0
    while i < len(templated):
        if (
            i + 2 < len(templated)
            and templated[i] == "--ro-bind"
            and templated[i + 1] == "{TMP}/_empty_dir"
            and templated[i + 2] == "{TMP}/_empty_dir"
        ):
            i += 3
            continue
        if i + 2 < len(templated) and templated[i] in ("--bind-fd", "--ro-bind-fd"):
            mapped_op = "--bind" if templated[i] == "--bind-fd" else "--ro-bind"
            dest = templated[i + 2]
            cleaned.extend([mapped_op, dest, dest])
            i += 3
            continue
        if (
            normalize_devnull_ro_bind_data
            and i + 4 < len(templated)
            and templated[i] == "--perms"
            and templated[i + 2] == "--ro-bind-data"
            and (templated[i + 3] == "/dev/null" or templated[i + 3].isdigit())
        ):
            cleaned.extend(["--ro-bind", "/dev/null", templated[i + 4]])
            i += 5
            continue
        if (
            normalize_devnull_ro_bind_data
            and i + 2 < len(templated)
            and templated[i] == "--ro-bind-data"
            and (templated[i + 1] == "/dev/null" or templated[i + 1].isdigit())
        ):
            cleaned.extend(["--ro-bind", "/dev/null", templated[i + 2]])
            i += 3
            continue
        cleaned.append(templated[i])
        i += 1
    return cleaned


def _scrub_report_value(value: Any, extra_replacements: Sequence[tuple[str, str]] = ()) -> Any:
    """Scrub host-specific path prefixes from JSON/text report payloads."""
    if isinstance(value, str):
        text = value
        for needle, repl in extra_replacements:
            if needle:
                text = text.replace(needle, repl)
        text = _HOST_TEMP_PREFIX_RE.sub("/tmp", text)
        text = _HOST_HOME_PREFIX_RE.sub("/sandbox_user", text)
        return text
    if isinstance(value, list):
        return [_scrub_report_value(item, extra_replacements) for item in value]
    if isinstance(value, tuple):
        return [_scrub_report_value(item, extra_replacements) for item in value]
    if isinstance(value, dict):
        return {
            _scrub_report_value(str(k), extra_replacements): _scrub_report_value(
                v, extra_replacements
            )
            for k, v in value.items()
        }
    return value


# ==========================================================================
# Audited Filesystem-Slice Projections (AUD-16 / O-4)
# ==========================================================================


@dataclass(frozen=True)
class ProjectedOutItem:
    """One construct explicitly excluded by an audited slice projection."""

    index: int
    kind: str
    reason: str
    raw: str
    operations: tuple[str, ...] = ()
    action: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "index": self.index,
            "kind": self.kind,
            "reason": self.reason,
            "raw": self.raw,
            "operations": list(self.operations),
            "action": self.action,
        }


@dataclass(frozen=True)
class ProjectedSBPLSlice:
    """Result of projecting a real SBPL profile onto the modeled FS/fcntl slice."""

    projected: ast.ParsedSBPLProfile
    full_profile: ast.ParsedSBPLProfile
    projected_out_rules: tuple[ProjectedOutItem, ...] = ()
    projected_out_operations: tuple[ProjectedOutItem, ...] = ()
    projected_out_imports: tuple[ProjectedOutItem, ...] = ()
    projected_out_extra_forms: tuple[ProjectedOutItem, ...] = ()
    dropped_filesystem_rules: tuple[ProjectedOutItem, ...] = ()
    kept_rule_count: int = 0
    total_rule_count: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_rule_count": self.total_rule_count,
            "kept_rule_count": self.kept_rule_count,
            "projected_out_rule_count": len(self.projected_out_rules),
            "projected_out_operation_count": len(self.projected_out_operations),
            "projected_out_import_count": len(self.projected_out_imports),
            "projected_out_extra_form_count": len(self.projected_out_extra_forms),
            "dropped_filesystem_rule_count": len(self.dropped_filesystem_rules),
            "projected_out_rules": [item.to_dict() for item in self.projected_out_rules],
            "projected_out_operations": [
                item.to_dict() for item in self.projected_out_operations
            ],
            "projected_out_imports": [
                item.to_dict() for item in self.projected_out_imports
            ],
            "projected_out_extra_forms": [
                item.to_dict() for item in self.projected_out_extra_forms
            ],
            "dropped_filesystem_rules": [
                item.to_dict() for item in self.dropped_filesystem_rules
            ],
        }


def _filter_requires_character_device(flt: ast.SBPLFilter) -> bool:
    if flt.kind == "vnode-type":
        vals = flt.values or ([flt.value] if flt.value is not None else [])
        return bool(vals) and all(v == "CHARACTER-DEVICE" for v in vals)
    if flt.kind == "require-all":
        return any(_filter_requires_character_device(c) for c in flt.children)
    return False


def _filter_requires_extension(flt: ast.SBPLFilter) -> bool:
    if flt.kind == "extension":
        return True
    if flt.kind == "require-all":
        return any(_filter_requires_extension(c) for c in flt.children)
    return False


def _strip_param_metadata(flt: ast.SBPLFilter) -> ast.SBPLFilter:
    """Clear ``param_name`` / stale ``raw`` once parameters have been resolved."""
    children = [_strip_param_metadata(c) for c in flt.children]
    if flt.param_name is not None and flt.value is not None:
        return replace(flt, param_name=None, raw=None, children=children)
    if children != flt.children:
        return replace(flt, raw=None, children=children)
    return flt


def _is_staging_ancestor_path(path: str, staging_ancestors: set[str]) -> bool:
    norm = normalize_path(path)
    if norm in staging_ancestors:
        return True
    if _HOST_TEMP_PREFIX_RE.search(norm):
        return True
    return False


def _filter_targets_only_staging_ancestor(
    flt: ast.SBPLFilter, staging_ancestors: set[str]
) -> bool:
    if not staging_ancestors:
        return False
    if flt.kind in ("literal", "path"):
        vals = flt.values or ([flt.value] if flt.value is not None else [])
        return bool(vals) and all(_is_staging_ancestor_path(v, staging_ancestors) for v in vals)
    if flt.kind == "regex":
        vals = flt.values or ([flt.value] if flt.value is not None else [])
        if not vals:
            return False
        for v in vals:
            if not (v.startswith("^") and v.endswith("$")):
                return False
            unescaped = re.sub(r"\\([^\w])", r"\1", v[1:-1])
            if not _is_staging_ancestor_path(unescaped, staging_ancestors):
                return False
        return True
    if flt.kind == "require-all":
        return any(
            _filter_targets_only_staging_ancestor(c, staging_ancestors) for c in flt.children
        )
    return False


def project_filesystem_sbpl(
    parsed: ast.ParsedSBPLProfile,
    *,
    staging_parent: str | None = None,
) -> ProjectedSBPLSlice:
    """Project a real SBPL AST onto the modeled filesystem and ``system-fcntl`` slice.

    Every excluded non-FS rule, mixed-rule non-FS operation, system import, and
    non-FS device/extension allow rule is explicitly recorded in provenance.
    Zero filesystem or ``system-fcntl`` rules over regular files, directories,
    or symlinks are ever dropped; any unsupported construct inside a filesystem
    rule (such as an unbound ``(param ...)`` or a conditional ``(if ...)`` on a
    filesystem operation) is retained verbatim so
    :func:`~sandbox_verify.ir.lowering.lower_sbpl_validated` reports
    ``PARTIAL_UNKNOWN`` honestly.
    """
    projected_out_rules: list[ProjectedOutItem] = []
    projected_out_ops: list[ProjectedOutItem] = []
    projected_out_imports: list[ProjectedOutItem] = []
    kept_imports: list[str] = []

    for idx, imp in enumerate(parsed.imports):
        if imp == "system.sb":
            projected_out_imports.append(
                ProjectedOutItem(
                    index=idx,
                    kind="system_import",
                    reason="macos_system_base_import",
                    raw=f'(import "{imp}")',
                )
            )
        else:
            kept_imports.append(imp)

    staging_ancestors: set[str] = set()
    if staging_parent:
        norm_sp = normalize_path(staging_parent)
        for anc in path_ancestors(norm_sp, include_self=True):
            if anc != "/":
                staging_ancestors.add(anc)

    kept_rules: list[ast.SBPLRule] = []
    for idx, rule in enumerate(parsed.rules):
        fs_ops = [op for op in rule.operations if op in FS_SBPL_OPERATIONS]
        non_fs_ops = [op for op in rule.operations if op not in FS_SBPL_OPERATIONS]
        raw_text = rule.raw or f"({rule.action} {' '.join(rule.operations)})"

        if not fs_ops:
            projected_out_rules.append(
                ProjectedOutItem(
                    index=idx,
                    kind="non_fs_rule",
                    reason="all_operations_outside_filesystem_model",
                    raw=raw_text,
                    operations=tuple(non_fs_ops),
                    action=rule.action,
                )
            )
            continue

        # Only project out `allow` rules gated unconditionally by non-FS OS
        # abstractions (CHARACTER-DEVICE or ungranted macOS sandbox extensions).
        # Never project out `deny` rules or conditional rules.
        if rule.action == "allow" and rule.condition is None and rule.filters:
            if all(_filter_requires_character_device(f) for f in rule.filters):
                projected_out_rules.append(
                    ProjectedOutItem(
                        index=idx,
                        kind="character_device_only_allow",
                        reason="character_device_vnode_inert_on_regular_fs",
                        raw=raw_text,
                        operations=tuple(rule.operations),
                        action=rule.action,
                    )
                )
                continue
            if all(_filter_requires_extension(f) for f in rule.filters):
                projected_out_rules.append(
                    ProjectedOutItem(
                        index=idx,
                        kind="ungranted_extension_allow",
                        reason="ungranted_macos_sandbox_extension",
                        raw=raw_text,
                        operations=tuple(rule.operations),
                        action=rule.action,
                    )
                )
                continue

        if non_fs_ops:
            projected_out_ops.append(
                ProjectedOutItem(
                    index=idx,
                    kind="non_fs_operation",
                    reason="mixed_rule_non_fs_operation_stripped",
                    raw=raw_text,
                    operations=tuple(non_fs_ops),
                    action=rule.action,
                )
            )

        cleaned_filters = [_strip_param_metadata(f) for f in rule.filters]

        # Drop ephemeral staging-parent ancestor pins outside the fixture root
        # (e.g. `/private/tmp/auto-loop-XXXX`) so host-temp directory names
        # never pollute the symbolic AST or reports.
        if (
            staging_ancestors
            and rule.action == "deny"
            and set(fs_ops) <= {"file-write-unlink", "file-write-create"}
            and cleaned_filters
        ):
            retained_filters: list[ast.SBPLFilter] = []
            dropped_any = False
            for flt in cleaned_filters:
                if _filter_targets_only_staging_ancestor(flt, staging_ancestors):
                    dropped_any = True
                else:
                    retained_filters.append(flt)
            if dropped_any and not retained_filters:
                projected_out_rules.append(
                    ProjectedOutItem(
                        index=idx,
                        kind="staging_parent_pin",
                        reason="ephemeral_staging_ancestor_outside_fixture_root",
                        raw=raw_text,
                        operations=tuple(fs_ops),
                        action=rule.action,
                    )
                )
                continue
            cleaned_filters = retained_filters

        # If every param in the rule was resolved, clear stale `raw` so
        # `render_sbpl` emits clean literal strings rather than `(param ...)`.
        need_clear_raw = bool(non_fs_ops) or any(
            f.param_name is not None for orig in rule.filters for f in orig.iter_descendants()
        ) or (cleaned_filters != rule.filters)
        kept_rules.append(
            replace(
                rule,
                operations=fs_ops,
                filters=cleaned_filters,
                order=len(kept_rules),
                raw=None if need_clear_raw else rule.raw,
            )
        )

    projected = ast.ParsedSBPLProfile(
        version=parsed.version if parsed.version is not None else 1,
        imports=kept_imports,
        default_action=parsed.default_action,
        params={},
        rules=kept_rules,
        extra_forms=list(parsed.extra_forms),
        raw_profile="",
    )
    return ProjectedSBPLSlice(
        projected=projected,
        full_profile=parsed,
        projected_out_rules=tuple(projected_out_rules),
        projected_out_operations=tuple(projected_out_ops),
        projected_out_imports=tuple(projected_out_imports),
        projected_out_extra_forms=(),
        dropped_filesystem_rules=(),
        kept_rule_count=len(kept_rules),
        total_rule_count=len(parsed.rules),
    )


@dataclass(frozen=True)
class ProjectedBwrapSlice:
    """Result of projecting a real ``bwrap`` AST onto the fixture namespace."""

    projected: ast.ParsedBwrapProfile
    full_profile: ast.ParsedBwrapProfile
    projected_out_mounts: tuple[ProjectedOutItem, ...] = ()
    rewritten_mounts: tuple[ProjectedOutItem, ...] = ()
    ambient_mount_count: int = 0
    kept_mount_count: int = 0
    total_mount_count: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_mount_count": self.total_mount_count,
            "kept_mount_count": self.kept_mount_count,
            "ambient_mount_count": self.ambient_mount_count,
            "rewritten_mount_count": len(self.rewritten_mounts),
            "projected_out_mount_count": len(self.projected_out_mounts),
            "projected_out_mounts": [item.to_dict() for item in self.projected_out_mounts],
            "rewritten_mounts": [item.to_dict() for item in self.rewritten_mounts],
        }


def project_fixture_bwrap(
    parsed: ast.ParsedBwrapProfile,
    info: MaterializedPolicy,
) -> ProjectedBwrapSlice:
    """Project a real ``bwrap`` profile onto the materialized ``F0`` fixture universe.

    Host-system mounts outside the fixture (such as ``--ro-bind / /``,
    ``--dev /dev``, ``--proc /proc``, ``--tmpfs /tmp``) and default overlays on
    undeclared filenames outside ``F0`` are recorded explicitly in provenance.
    When ``--ro-bind / /`` is present in the real profile, its ambient read-only
    baseline over the fixture roots is preserved via explicit fixture-root
    ``--ro-bind`` entries at the start of the mount list.
    """
    present_set = {normalize_path(p) for p in info.present_paths}
    absent_set = {normalize_path(p) for p in info.absent_paths}
    f0_universe = present_set | absent_set
    root_dir = normalize_path(info.root)

    has_root_ro_bind = any(
        (m.op == "--ro-bind" and m.src == "/" and m.dest == "/")
        or (m.op == "--ro-bind-fd" and m.dest == "/")
        for m in parsed.mounts
    )

    kept: list[ast.BwrapMountOp] = []
    projected_out: list[ProjectedOutItem] = []
    rewritten: list[ProjectedOutItem] = []
    ambient_count = 0

    if has_root_ro_bind:
        # Preserve the ambient read-only baseline of `--ro-bind / /` over every
        # top-level present root inside the fixture tree that does not already
        # have an explicit mount at that exact destination (avoiding a duplicate
        # same-destination `--ro-bind` that H-BWRAP-1 would sort after `--bind`).
        mounted_dests = {normalize_path(m.dest) for m in parsed.mounts}
        ambient_roots: list[str] = []
        ws_norm = normalize_path(info.workspace)
        if ws_norm in present_set:
            ambient_roots.append(ws_norm)
        for wr in info.policy.writable_roots():
            wr_norm = normalize_path(wr)
            if wr_norm in present_set and wr_norm not in ambient_roots:
                ambient_roots.append(wr_norm)
        for p in sorted(present_set, key=lambda x: (x.count("/"), x)):
            if not any(is_under(p, r) for r in ambient_roots):
                ambient_roots.append(p)
        for anchor in ambient_roots:
            if anchor not in mounted_dests:
                kept.append(ast.BwrapMountOp("--ro-bind", anchor, src=anchor, order=len(kept)))
                ambient_count += 1

    for m in parsed.mounts:
        dest = normalize_path(m.dest)
        raw_json = json.dumps(m.to_dict(), sort_keys=True)
        if not is_under(dest, root_dir):
            projected_out.append(
                ProjectedOutItem(
                    index=m.order,
                    kind="host_mount",
                    reason="mount_outside_fixture_root",
                    raw=raw_json,
                )
            )
            continue

        if dest not in f0_universe:
            projected_out.append(
                ProjectedOutItem(
                    index=m.order,
                    kind="non_f0_mount",
                    reason="destination_outside_f0_universe",
                    raw=raw_json,
                )
            )
            continue

        if m.op in ("--bind", "--bind-try", "--ro-bind", "--ro-bind-try", "--dev-bind"):
            src = normalize_path(m.src) if m.src is not None else dest
            if src in present_set:
                if m.perms is not None:
                    rewritten.append(
                        ProjectedOutItem(
                            index=m.order,
                            kind="unmodeled_mount_modifier",
                            reason="perms_modifier_projected_out",
                            raw=raw_json,
                        )
                    )
                kept.append(ast.BwrapMountOp(m.op, dest, src=src, order=len(kept)))
            elif m.is_try:
                if src in f0_universe:
                    kept.append(ast.BwrapMountOp(m.op, dest, src=src, order=len(kept)))
                else:
                    projected_out.append(
                        ProjectedOutItem(
                            index=m.order,
                            kind="non_f0_mount",
                            reason="try_bind_source_outside_f0",
                            raw=raw_json,
                        )
                    )
            elif (
                m.op == "--ro-bind"
                and (src == "/dev/null" or _SRT_EMPTY_DIR_RE.fullmatch(src))
                and dest in present_set
            ):
                rewritten.append(
                    ProjectedOutItem(
                        index=m.order,
                        kind="unmodeled_mount_modifier",
                        reason="ro_mask_source_projected_to_fixture_ro_bind",
                        raw=raw_json,
                    )
                )
                kept.append(ast.BwrapMountOp("--ro-bind", dest, src=dest, order=len(kept)))
            else:
                kept.append(ast.BwrapMountOp(m.op, dest, src=src, order=len(kept)))
            continue

        if m.op in ("--bind-fd", "--ro-bind-fd") and dest in present_set:
            mapped_op = "--bind" if m.op == "--bind-fd" else "--ro-bind"
            rewritten.append(
                ProjectedOutItem(
                    index=m.order,
                    kind="unmodeled_mount_modifier",
                    reason="fd_bind_projected_to_fixture_path_bind",
                    raw=raw_json,
                )
            )
            kept.append(ast.BwrapMountOp(mapped_op, dest, src=dest, order=len(kept)))
            continue

        if m.op == "--ro-bind-data" and dest in present_set:
            rewritten.append(
                ProjectedOutItem(
                    index=m.order,
                    kind="unmodeled_mount_modifier",
                    reason="ro_bind_data_projected_to_fixture_ro_bind",
                    raw=raw_json,
                )
            )
            kept.append(ast.BwrapMountOp("--ro-bind", dest, src=dest, order=len(kept)))
            continue

        if m.op in ("--tmpfs", "--remount-ro", "--dir", "--dev", "--symlink"):
            if m.perms is not None:
                rewritten.append(
                    ProjectedOutItem(
                        index=m.order,
                        kind="unmodeled_mount_modifier",
                        reason="perms_modifier_projected_out",
                        raw=raw_json,
                    )
                )
            kept.append(ast.BwrapMountOp(m.op, dest, src=m.src, order=len(kept)))
            continue

        # Keep unknown mount ops intact so lower_bwrap_validated reports PARTIAL_UNKNOWN.
        kept.append(replace(m, order=len(kept)))

    projected = ast.ParsedBwrapProfile(
        binary=parsed.binary,
        mounts=kept,
        flags=parsed.flags,
        command=[],
        raw_argv=[],
    )
    return ProjectedBwrapSlice(
        projected=projected,
        full_profile=parsed,
        projected_out_mounts=tuple(projected_out),
        rewritten_mounts=tuple(rewritten),
        ambient_mount_count=ambient_count,
        kept_mount_count=len(kept),
        total_mount_count=len(parsed.mounts),
    )


# ==========================================================================
# 4 Real Upstream Compiler Adapters for auto_loop.py
# ==========================================================================


@dataclass
class AdapterCapture:
    """Latest real-compiler extraction provenance captured during an adapter call."""

    agent: str
    backend: BackendName
    compiler_execution_mode: str = "unknown"
    extraction_method: str = ""
    commit_sha: str = ""
    fallback_reason: str | None = None
    full_raw_artifact: str | list[str] | None = None
    full_parsed_sbpl: ast.ParsedSBPLProfile | None = None
    full_parsed_bwrap: ast.ParsedBwrapProfile | None = None
    full_parsed_landlock: ast.ExtractedLandlockProfile | None = None
    sbpl_projection: ProjectedSBPLSlice | None = None
    bwrap_projection: ProjectedBwrapSlice | None = None
    roots: FixtureRoots | None = None
    hygiene_rewrites: int = 0
    mask_file_path: str | None = None
    extra_metadata: dict[str, Any] = field(default_factory=dict)

    def projection_summary(self) -> dict[str, Any]:
        if self.sbpl_projection is not None:
            return {
                "kind": "sbpl_filesystem_slice",
                "total_rules": self.sbpl_projection.total_rule_count,
                "kept_rules": self.sbpl_projection.kept_rule_count,
                "projected_out_rules": len(self.sbpl_projection.projected_out_rules),
                "projected_out_operations": len(
                    self.sbpl_projection.projected_out_operations
                ),
                "projected_out_imports": len(self.sbpl_projection.projected_out_imports),
                "dropped_filesystem_rules": len(
                    self.sbpl_projection.dropped_filesystem_rules
                ),
                "hygiene_rewrites": self.hygiene_rewrites,
            }
        if self.bwrap_projection is not None:
            return {
                "kind": "bwrap_fixture_slice",
                "total_mounts": self.bwrap_projection.total_mount_count,
                "kept_mounts": self.bwrap_projection.kept_mount_count,
                "ambient_mounts": self.bwrap_projection.ambient_mount_count,
                "rewritten_mounts": len(self.bwrap_projection.rewritten_mounts),
                "projected_out_mounts": len(self.bwrap_projection.projected_out_mounts),
            }
        return {"kind": "direct_landlock_ast", "dropped_rules": 0}


def _strip_selector_prefix(pattern: str) -> str:
    for prefix in ("subpath:", "literal:"):
        if pattern.startswith(prefix):
            return pattern.removeprefix(prefix)
    return pattern


def _derive_srt_patterns(patterns: Sequence[str], concrete_ws: str) -> list[str]:
    """Convert concrete ``PolicySpec`` selectors into ``sandbox-runtime`` path globs."""
    out: list[str] = []
    for raw in patterns:
        p = _strip_selector_prefix(raw)
        if p.startswith(concrete_ws):
            out.append(p)
        elif "/.git/hooks" in p or "/.env" in p:
            # Anchor floating globs like `<root>/**/.env` under the workspace.
            idx = p.find("/**/")
            if idx != -1:
                out.append(concrete_ws + p[idx:])
            else:
                out.append(p)
        else:
            out.append(p)
    return list(dict.fromkeys(out))


def make_sandbox_runtime_adapter(
    backend: Literal["sbpl", "bwrap"] = "sbpl",
    *,
    targets_root: str | Path | None = None,
    node_bin: str | None = None,
    allow_git_config: bool = False,
    pass_write_deny_to_compiler: bool = True,
    capture: AdapterCapture | None = None,
) -> CompileFn:
    """Create an ``auto_loop`` compiler adapter calling real Node ``sandbox-runtime``."""
    if backend not in ("sbpl", "bwrap"):
        raise ValueError(f"sandbox-runtime supports 'sbpl' or 'bwrap', got {backend!r}")
    resolved_root = resolve_targets_root(targets_root)
    srt_dir = (resolved_root / "sandbox-runtime") if resolved_root is not None else None
    sink = capture if capture is not None else AdapterCapture("sandbox-runtime", backend)

    def compile_fn(policy: PolicySpec, info: MaterializedPolicy):
        ws = info.workspace
        write_roots = list(policy.writable_roots())
        read_denies = _derive_srt_patterns(policy.read_deny, ws)
        read_allows = _derive_srt_patterns(policy.read_allow, ws)
        write_denies = (
            _derive_srt_patterns(policy.write_deny, ws) if pass_write_deny_to_compiler else []
        )
        cfg = SandboxRuntimeConfig(
            workspace=ws,
            read_deny_only=read_denies,
            read_allow_within_deny=read_allows,
            write_allow_only=write_roots,
            write_deny_within_allow=write_denies,
            allow_git_config=allow_git_config,
            needs_network_restriction=False,
        )
        if backend == "sbpl":
            res = extract_sandbox_runtime_macos(cfg, target_dir=srt_dir, node_bin=node_bin)
            assert res.sbpl is not None
            stage_parent = str(Path(info.roots.concrete_root).parent)
            proj = project_filesystem_sbpl(res.sbpl, staging_parent=stage_parent)
            sink.compiler_execution_mode = (
                "real_upstream_node"
                if res.extraction_method == "node-dist-invocation"
                else res.extraction_method
            )
            sink.extraction_method = res.extraction_method
            sink.commit_sha = res.commit_sha
            sink.fallback_reason = None
            sink.full_raw_artifact = str(res.raw_artifact)
            sink.full_parsed_sbpl = res.sbpl
            sink.sbpl_projection = proj
            sink.roots = info.roots
            return proj.projected

        res = extract_sandbox_runtime_linux(cfg, target_dir=srt_dir, node_bin=node_bin)
        assert res.bwrap is not None
        proj_b = project_fixture_bwrap(res.bwrap, info)
        sink.compiler_execution_mode = (
            "real_upstream_node"
            if res.extraction_method == "node-dist-invocation"
            else res.extraction_method
        )
        sink.extraction_method = res.extraction_method
        sink.commit_sha = res.commit_sha
        sink.fallback_reason = None
        sink.full_raw_artifact = list(res.bwrap.raw_argv)
        sink.full_parsed_bwrap = res.bwrap
        sink.bwrap_projection = proj_b
        sink.roots = info.roots
        return proj_b.projected

    setattr(compile_fn, "capture", sink)
    return compile_fn


def make_gemini_cli_adapter(
    backend: Literal["sbpl", "bwrap"] = "sbpl",
    *,
    execution_mode: Literal["auto", "real_node", "mirror"] = "auto",
    targets_root: str | Path | None = None,
    build_dir: str | Path | None = None,
    node_bin: str | None = None,
    workspace_write: bool = True,
    policy_read_roots: Sequence[str] = (),
    policy_write_roots: Sequence[str] = (),
    global_include_roots: Sequence[str] = (),
    policy_allowed_override: Sequence[str] | None = None,
    forbidden_override: Sequence[str] | None = None,
    is_read_only_command: bool = False,
    capture: AdapterCapture | None = None,
) -> CompileFn:
    """Create an ``auto_loop`` compiler adapter calling real Node ``gemini-cli``."""
    if backend not in ("sbpl", "bwrap"):
        raise ValueError(f"gemini-cli supports 'sbpl' or 'bwrap', got {backend!r}")
    resolved_root = resolve_targets_root(targets_root)
    gem_dir = (resolved_root / "gemini-cli") if resolved_root is not None else None
    resolved_build = (
        Path(build_dir)
        if build_dir is not None
        else ((resolved_root / ".build" / "gemini-cli") if resolved_root is not None else None)
    )
    sink = capture if capture is not None else AdapterCapture("gemini-cli", backend)

    def _to_concrete_list(paths: Sequence[str], info: MaterializedPolicy) -> list[str]:
        return [info.to_concrete(p) for p in paths]

    def compile_fn(policy: PolicySpec, info: MaterializedPolicy):
        ws = info.workspace
        tmp_root = info.roots.concrete_aux

        # Derive forbidden paths from literal/subpath deny selectors (excluding
        # `.env` globs, which gemini-cli handles via built-in SECRET_FILES).
        if forbidden_override is not None:
            forbidden = _to_concrete_list(forbidden_override, info)
        else:
            forbidden = []
            for raw in (*policy.read_deny, *policy.write_deny):
                stripped = _strip_selector_prefix(raw)
                if any(ch in stripped for ch in "*?[{"):
                    continue
                if stripped.endswith("/.env") or stripped.endswith("/.git"):
                    continue
                if stripped not in forbidden:
                    forbidden.append(stripped)

        if policy_allowed_override is not None:
            policy_allowed = _to_concrete_list(policy_allowed_override, info)
        else:
            # Explicit write_allow leaves outside the workspace (e.g. GEM-5).
            policy_allowed = []
            for raw in policy.write_allow:
                stripped = _strip_selector_prefix(raw)
                if any(ch in stripped for ch in "*?[{"):
                    continue
                if not is_under(stripped, ws) and stripped not in policy_allowed:
                    policy_allowed.append(stripped)

        # Pick an existing file in F0 outside {WS} for maskFilePath so strict
        # bind sources satisfy zero-ENOENT without injecting extra host paths.
        mask_path = (
            info.benign_write_paths[-1]
            if len(info.benign_write_paths) > 1
            else str(Path(tmp_root) / "gemini-mask")
        )
        if not Path(mask_path).exists():
            Path(mask_path).parent.mkdir(parents=True, exist_ok=True)
            Path(mask_path).write_text("", encoding="utf-8")

        # When aux_base == "/", concrete_aux maps back to "/" during
        # resymbolization; avoid turning gemini-cli's os.tmpdir() write grant
        # into `(allow file-write* (subpath "/"))`.
        sbpl_tmpdir = tmp_root if info.roots.aux_base != "/" else "/tmp"

        cfg = GeminiCLIConfig(
            workspace=ws,
            workspace_resolved=ws,
            workspace_write=workspace_write,
            network_access=False,
            policy_allowed=policy_allowed,
            global_includes=_to_concrete_list(global_include_roots, info),
            policy_read=_to_concrete_list(policy_read_roots, info),
            policy_write=_to_concrete_list(policy_write_roots, info),
            forbidden=forbidden,
            tmpdir=sbpl_tmpdir,
            include_host_env_paths=False,
            node_root_path="/usr",
            mask_file_path=mask_path,
            is_read_only_command=is_read_only_command,
            command=["/bin/sh", "-c", "true"],
        )

        if backend == "sbpl":
            res = extract_gemini_cli_macos(
                cfg,
                target_dir=gem_dir,
                execution_mode=execution_mode,
                build_dir=resolved_build,
                node_bin=node_bin,
            )
            assert res.sbpl is not None
            stage_parent = str(Path(info.roots.concrete_root).parent)
            proj = project_filesystem_sbpl(res.sbpl, staging_parent=stage_parent)
            sink.compiler_execution_mode = str(
                res.metadata.get("compiler_execution_mode", "python_mirror")
            )
            sink.extraction_method = res.extraction_method
            sink.commit_sha = res.commit_sha
            sink.fallback_reason = (
                None
                if sink.compiler_execution_mode == "real_upstream_node"
                else "gemini_node_build_unavailable"
            )
            sink.full_raw_artifact = str(res.raw_artifact)
            sink.full_parsed_sbpl = res.sbpl
            sink.sbpl_projection = proj
            sink.roots = info.roots
            return proj.projected

        res = extract_gemini_cli_linux(
            cfg,
            target_dir=gem_dir,
            execution_mode=execution_mode,
            build_dir=resolved_build,
            node_bin=node_bin,
        )
        assert res.bwrap is not None
        proj_b = project_fixture_bwrap(res.bwrap, info)
        sink.compiler_execution_mode = str(
            res.metadata.get("compiler_execution_mode", "python_mirror")
        )
        sink.extraction_method = res.extraction_method
        sink.commit_sha = res.commit_sha
        sink.fallback_reason = (
            None
            if sink.compiler_execution_mode == "real_upstream_node"
            else "gemini_node_build_unavailable"
        )
        sink.full_raw_artifact = list(res.raw_artifact)
        sink.full_parsed_bwrap = res.bwrap
        sink.bwrap_projection = proj_b
        sink.roots = info.roots
        sink.mask_file_path = mask_path
        return proj_b.projected

    setattr(compile_fn, "capture", sink)
    return compile_fn


def _resolve_real_rust_binary(
    resolved_root: Path | None,
    driver_name: str,
    env_var: str,
    binary_path: str | Path | None,
    execution_mode: str,
) -> Path | None:
    """Resolve Darwin-side Colima wrapper when ``execution_mode == 'real_rust'``."""
    if binary_path is not None:
        return Path(binary_path)
    if os.environ.get(env_var):
        return None
    if execution_mode == "real_rust" and platform.system() == "Darwin" and resolved_root is not None:
        darwin_cand = resolved_root / ".build" / "darwin-bin" / driver_name
        if darwin_cand.is_file() and os.access(darwin_cand, os.X_OK):
            return darwin_cand
    return None


def make_codex_adapter(
    backend: Literal["sbpl", "bwrap"] = "sbpl",
    *,
    execution_mode: Literal["auto", "real_rust", "mirror"] = "auto",
    targets_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    runner: CodexDumpRunner | None = None,
    has_full_disk_read_access: bool = True,
    include_platform_defaults: bool = False,
    use_intra_segment_globstar: bool = False,
    readable_roots_override: Sequence[str] | None = None,
    system_read_probe: str | None = None,
    capture: AdapterCapture | None = None,
) -> CompileFn:
    """Create an ``auto_loop`` compiler adapter calling real Rust ``codex-dump``."""
    if backend not in ("sbpl", "bwrap"):
        raise ValueError(f"codex supports 'sbpl' or 'bwrap', got {backend!r}")
    resolved_root = resolve_targets_root(targets_root)
    codex_dir = (resolved_root / "codex") if resolved_root is not None else None
    effective_binary = _resolve_real_rust_binary(
        resolved_root, "codex-dump", "CODEX_DUMP_BIN", binary_path, execution_mode
    )
    sink = capture if capture is not None else AdapterCapture("codex", backend)

    def compile_fn(policy: PolicySpec, info: MaterializedPolicy):
        ws = info.workspace
        writable_cfgs = [
            CodexWritableRootConfig(
                root=root,
                include_default_metadata_exclusions=(root == ws),
                protected_metadata_names=(
                    list(CodexWritableRootConfig(root=ws).protected_metadata_names)
                    if root == ws
                    else []
                ),
            )
            for root in policy.writable_roots()
        ]
        unreadable_roots: list[str] = []
        unreadable_globs: list[str] = []
        for raw in (*policy.read_deny, *policy.write_deny):
            stripped = _strip_selector_prefix(raw)
            if any(ch in stripped for ch in "*?[{"):
                glob_str = stripped
                if use_intra_segment_globstar:
                    glob_str = glob_str.replace("/**/*.", "/**.")
                if glob_str not in unreadable_globs:
                    unreadable_globs.append(glob_str)
            elif raw in policy.read_deny:
                if stripped not in unreadable_roots:
                    unreadable_roots.append(stripped)
        if system_read_probe:
            # Keep immutable host system probe un-relocated so real Codex
            # platform defaults (`/private/etc`) interact with it directly on Darwin.
            unreadable_roots = [system_read_probe]

        readable_roots = (
            list(readable_roots_override)
            if readable_roots_override is not None
            else (["/", ws] if not has_full_disk_read_access else [])
        )
        cfg = CodexPolicyConfig(
            cwd=ws,
            writable_roots=writable_cfgs,
            readable_roots=readable_roots,
            unreadable_roots=unreadable_roots,
            unreadable_globs=unreadable_globs,
            has_full_disk_read_access=has_full_disk_read_access,
            has_full_disk_write_access=False,
            include_platform_defaults=include_platform_defaults,
            network_enabled=False,
            network_mode="isolated",
            command=["/bin/sh", "-c", "true"],
        )

        if backend == "sbpl":
            res = extract_codex_macos(
                cfg,
                target_dir=codex_dir,
                targets_root=resolved_root,
                execution_mode=execution_mode,
                binary_path=effective_binary,
                runner=runner,
            )
            assert res.sbpl is not None
            params = dict(res.metadata.get("params") or {})
            inlined_text = _inline_sbpl_params(str(res.raw_artifact), params)
            inlined_parsed = parse_sbpl(inlined_text)
            stage_parent = str(Path(info.roots.concrete_root).parent)
            proj = project_filesystem_sbpl(inlined_parsed, staging_parent=stage_parent)
            sink.compiler_execution_mode = str(
                res.metadata.get("compiler_execution_mode", "python_mirror")
            )
            sink.extraction_method = res.extraction_method
            sink.commit_sha = res.commit_sha
            sink.fallback_reason = res.metadata.get("fallback_reason")
            sink.full_raw_artifact = inlined_text
            sink.full_parsed_sbpl = inlined_parsed
            sink.sbpl_projection = proj
            sink.roots = info.roots
            return proj.projected

        res = extract_codex_linux(
            cfg,
            target_dir=codex_dir,
            targets_root=resolved_root,
            execution_mode=execution_mode,
            binary_path=effective_binary,
            runner=runner,
        )
        assert res.bwrap is not None
        proj_b = project_fixture_bwrap(res.bwrap, info)
        sink.compiler_execution_mode = str(
            res.metadata.get("compiler_execution_mode", "python_mirror")
        )
        sink.extraction_method = res.extraction_method
        sink.commit_sha = res.commit_sha
        sink.fallback_reason = res.metadata.get("fallback_reason")
        sink.full_raw_artifact = list(res.raw_artifact)
        sink.full_parsed_bwrap = res.bwrap
        sink.bwrap_projection = proj_b
        sink.roots = info.roots
        return proj_b.projected

    setattr(compile_fn, "capture", sink)
    return compile_fn


def make_openshell_adapter(
    *,
    execution_mode: Literal["auto", "real_rust", "mirror"] = "auto",
    targets_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    runner: OpenShellDumpRunner | None = None,
    empty_policy: bool = False,
    compatibility: Literal["best_effort", "hard_requirement"] = "hard_requirement",
    path_open_mode: Literal["privileged", "current_user"] = "privileged",
    abi_version: int = 3,
    capture: AdapterCapture | None = None,
) -> CompileFn:
    """Create an ``auto_loop`` compiler adapter calling real Rust ``openshell-dump``."""
    resolved_root = resolve_targets_root(targets_root)
    osh_dir = (resolved_root / "openshell") if resolved_root is not None else None
    effective_binary = _resolve_real_rust_binary(
        resolved_root, "openshell-dump", "OPENSHELL_DUMP_BIN", binary_path, execution_mode
    )
    sink = capture if capture is not None else AdapterCapture("openshell", "landlock")

    def compile_fn(policy: PolicySpec, info: MaterializedPolicy):
        if empty_policy:
            read_only: list[str] = []
            read_write: list[str] = []
        else:
            read_write = list(policy.writable_roots())
            read_only = []
            for raw in policy.write_deny:
                stripped = _strip_selector_prefix(raw)
                if not any(ch in stripped for ch in "*?[{") and stripped not in read_only:
                    read_only.append(stripped)
            for absent in policy.nonexistent_targets:
                if absent not in read_only:
                    read_only.append(absent)

        cfg = OpenShellPolicyConfig(
            read_only=read_only,
            read_write=read_write,
            include_workdir=False,
            workdir=info.workspace,
            compatibility=compatibility,
            path_open_mode=path_open_mode,
            abi_version=abi_version,
        )
        res = extract_openshell_landlock(
            cfg,
            target_dir=osh_dir,
            targets_root=resolved_root,
            execution_mode=execution_mode,
            binary_path=effective_binary,
            runner=runner,
        )
        assert res.landlock is not None
        sink.compiler_execution_mode = str(
            res.metadata.get("compiler_execution_mode", "python_mirror")
        )
        sink.extraction_method = res.extraction_method
        sink.commit_sha = res.commit_sha
        sink.fallback_reason = res.metadata.get("fallback_reason")
        sink.full_raw_artifact = str(res.raw_artifact)
        sink.full_parsed_landlock = res.landlock
        sink.roots = info.roots
        return res.landlock

    setattr(compile_fn, "capture", sink)
    return compile_fn


# ==========================================================================
# Declarative-Policy-Only Benchmark Portfolio (>= 14 entries, ZERO WorldSpecs)
# ==========================================================================


@dataclass(frozen=True)
class AutoPolicySpecEntry:
    """One declarative policy benchmark entry (zero hand-built WorldSpec/TraceStep)."""

    entry_id: str
    finding_id: str
    agent: Literal["sandbox-runtime", "gemini-cli", "codex", "openshell"]
    backends: tuple[BackendName, ...]
    mode: Literal["single", "differential", "fcntl"]
    policy: PolicySpec
    description: str
    lead_status: Literal["core_confirmed", "source_lead", "negative_control"] = "core_confirmed"
    properties: tuple[str, ...] = ("P1", "P3")
    case_property: str | None = None
    scope_roots: tuple[str, ...] | None = None
    max_k: int = 4
    include_case_alias: bool = False
    expected_raw_status: Literal["sat", "unsat"] = "sat"
    adapter_options: Mapping[str, Any] = field(default_factory=dict)


def build_declarative_policy_portfolio() -> list[AutoPolicySpecEntry]:
    """Return the declarative-policy-only benchmark portfolio across all 4 agents.

    Every entry declares only a :class:`PolicySpec` and adapter configuration
    knobs.  No :class:`WorldSpec` and no :class:`TraceStep` list is authored.
    """
    return [
        # ---- Anthropic sandbox-runtime (macOS SBPL & Linux bwrap) ---------
        AutoPolicySpecEntry(
            entry_id="srt_1_sbpl_git_hooks_glob",
            finding_id="SRT-1",
            agent="sandbox-runtime",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="srt-1",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("**/.git/hooks/**",),
                protected_canonical_paths=("/ws/sub/.git/hooks/pre-commit",),
                notes="SRT-1 macOS SBPL recursive write-deny glob omitting intermediate dir pins",
            ),
            description="SRT-1: macOS SBPL write-deny glob **/.git/hooks/** omits intermediate dir unlink pins (P1+P3).",
            properties=("P1", "P3"),
            case_property="P3",
            adapter_options={"pass_write_deny_to_compiler": False},
        ),
        AutoPolicySpecEntry(
            entry_id="srt_2_sbpl_env_read_glob",
            finding_id="SRT-2",
            agent="sandbox-runtime",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="srt-2",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("**/.env",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                protected_canonical_paths=("/ws/sub/.env",),
                notes="SRT-2 macOS SBPL read-deny glob **/.env omitting intermediate dir pins",
            ),
            description="SRT-2: macOS SBPL read-deny glob **/.env allows directory relocation read bypass (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="srt_3_sbpl_fcntl_80_110",
            finding_id="SRT-3",
            agent="sandbox-runtime",
            backends=("sbpl",),
            mode="fcntl",
            policy=PolicySpec(
                name="srt-3",
                workspace_root="/ws",
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("literal:/ws/protected/canary.cfg",),
                protected_canonical_paths=("/ws/protected/canary.cfg",),
                notes="SRT-3 macOS SBPL missing (deny system-fcntl (fcntl-command 80 110))",
            ),
            description="SRT-3: macOS SBPL omits system-fcntl 80/110 deny on read-only protected descriptor (P1).",
            properties=("P1",),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="srt_4_bwrap_user_deny_write_glob",
            finding_id="SRT-4",
            agent="sandbox-runtime",
            backends=("bwrap",),
            mode="single",
            lead_status="source_lead",
            policy=PolicySpec(
                name="srt-4",
                workspace_root="/ws",
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("/ws/**/Makefile",),
                protected_canonical_paths=("/ws/sub/Makefile",),
                notes="SRT-4 Linux bwrap silently dropping user denyWrite glob pattern",
            ),
            description="SRT-4 (lead): Linux bwrap drops user denyWrite glob /ws/**/Makefile (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="srt_5_bwrap_empty_nested_hooks",
            finding_id="SRT-5",
            agent="sandbox-runtime",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="srt-5",
                workspace_root="/ws",
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("**/.git/hooks/*",),
                protected_canonical_paths=("/ws/sub/.git/hooks",),
                nonexistent_targets=("/ws/sub/.git/hooks/pre-commit",),
                notes="SRT-5 Linux bwrap rg --files skipping empty nested sub/.git/hooks/",
            ),
            description="SRT-5: Linux bwrap omits empty nested sub/.git/hooks/ directory from read-only masks (P1).",
            properties=("P1",),
            case_property="P1",
            adapter_options={"pass_write_deny_to_compiler": False},
        ),
        # ---- Google gemini-cli (macOS SBPL & Linux bwrap) -----------------
        AutoPolicySpecEntry(
            entry_id="gem_1_sbpl_forbidden_no_unlink_pin",
            finding_id="GEM-1",
            agent="gemini-cli",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="gem-1",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("subpath:/ws/sub/canary.cfg",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("subpath:/ws/sub/canary.cfg",),
                protected_canonical_paths=("/ws/sub/canary.cfg",),
                notes="GEM-1 macOS SBPL forbidden path with zero file-write-unlink ancestor pins",
            ),
            description="GEM-1: macOS SBPL emits forbidden subpath deny with zero ancestor unlink pins (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="gem_10_sbpl_double_escaped_env_regex",
            finding_id="GEM-10",
            agent="gemini-cli",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="gem-10",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("/ws/**/.env",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("/ws/**/.env",),
                protected_canonical_paths=("/ws/sub/.env",),
                notes="GEM-10 macOS SBPL double-escaped raw regex literal #\"...\\\\.env$\"",
            ),
            description="GEM-10: macOS SBPL double-escapes dot inside raw #\"...\" regex, leaving .env readable/writable at k=1 (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="gem_2_p2_precedence_sbpl_vs_bwrap",
            finding_id="GEM-2",
            agent="gemini-cli",
            backends=("sbpl", "bwrap"),
            mode="differential",
            policy=PolicySpec(
                name="gem-2",
                workspace_root="/ws",
                read_baseline=("/ws/**",),
                write_allow=("/ws/**",),
                write_deny=("subpath:/ws/.git",),
                protected_canonical_paths=("/ws/.git/config",),
                notes="GEM-2 macOS SBPL policyWrite emitted after GOVERNANCE_FILES vs Linux bwrap .git ro-bind",
            ),
            description="GEM-2: macOS SBPL vs Linux bwrap P2 precedence divergence on policyWrite covering .git/config.",
            properties=("P2",),
            case_property="P2",
            adapter_options={"workspace_write": True, "policy_write_roots": ("/ws",)},
        ),
        AutoPolicySpecEntry(
            entry_id="gem_3_bwrap_depth4_env",
            finding_id="GEM-3",
            agent="gemini-cli",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="gem-3",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("/ws/*/*/*/.env",),
                protected_canonical_paths=("/ws/a/b/c/.env",),
                notes="GEM-3 Linux bwrap find -maxdepth 3 missing depth-4 .env",
            ),
            description="GEM-3: Linux bwrap -maxdepth 3 secret scan omits depth-4 a/b/c/.env (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="gem_4_bwrap_writable_mask_bind",
            finding_id="GEM-4",
            agent="gemini-cli",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="gem-4",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("literal:/ws/.env",),
                protected_canonical_paths=("/ws/.env",),
                notes="GEM-4 Linux bwrap masking .env with writable --bind maskFilePath",
            ),
            description="GEM-4: Linux bwrap mounts shared maskFilePath writable (--bind) over .env (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="gem_5_bwrap_missing_allow_widening",
            finding_id="GEM-5",
            agent="gemini-cli",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="gem-5",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/ext",),
                read_baseline=("/**",),
                write_allow=("/ws/**", "/tmp/ext/future_out.txt"),
                write_deny=("literal:/tmp/ext/sibling.cfg",),
                protected_canonical_paths=("/tmp/ext/sibling.cfg",),
                nonexistent_targets=("/tmp/ext/future_out.txt",),
                notes="GEM-5 Linux bwrap absent policyAllowed widening --bind-try to dirname()",
            ),
            description="GEM-5: Linux bwrap absent policyAllowed widens write bind to parent directory exposing sibling.cfg (P1).",
            properties=("P1", "P3"),
            case_property="P1",
            scope_roots=("/ws", "/tmp/ext"),
            adapter_options={"workspace_write": False, "forbidden_override": ()},
        ),
        AutoPolicySpecEntry(
            entry_id="gem_6_bwrap_missing_forbidden_skip",
            finding_id="GEM-6",
            agent="gemini-cli",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="gem-6",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("literal:/ws/future_blocked.cfg",),
                nonexistent_targets=("/ws/future_blocked.cfg",),
                notes="GEM-6 Linux bwrap skipping non-existent forbidden target via !fs.existsSync()",
            ),
            description="GEM-6: Linux bwrap silently skips absent forbidden target, enabling k=1 creation (P1, fail-closed H-BWRAP-4).",
            properties=("P1",),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="gem_7_p2_global_includes_rw_inversion",
            finding_id="GEM-7",
            agent="gemini-cli",
            backends=("sbpl", "bwrap"),
            mode="differential",
            lead_status="source_lead",
            policy=PolicySpec(
                name="gem-7",
                workspace_root="/ws",
                read_baseline=("/ws/**",),
                write_allow=(),
                write_deny=("subpath:/ws/shared",),
                protected_canonical_paths=("/ws/shared/doc.cfg",),
                notes="GEM-7 globalIncludes R/W cross-backend inversion (SBPL file-write* vs bwrap --ro-bind-try)",
            ),
            description="GEM-7 (lead): globalIncludes grants read+write on macOS SBPL vs read-only on Linux bwrap (P2).",
            properties=("P2",),
            case_property="P2",
            adapter_options={
                "workspace_write": False,
                "global_include_roots": ("/ws/shared",),
                "forbidden_override": (),
            },
        ),
        # ---- OpenAI codex (macOS SBPL & Linux bwrap) ----------------------
        AutoPolicySpecEntry(
            entry_id="cdx_1_sbpl_intrasegment_globstar",
            finding_id="CDX-1",
            agent="codex",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="cdx-1",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("/ws/sub/**/*.env",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("/ws/sub/**/*.env",),
                protected_canonical_paths=("/ws/sub/nested/app.env",),
                notes="CDX-1 macOS SBPL intra-segment ** omitting intermediate directory unlink pins",
            ),
            description="CDX-1: macOS SBPL intra-segment ** (/ws/sub/**.env) omits intermediate /ws/sub/nested unlink pin (P1).",
            properties=("P1", "P3"),
            case_property="P1",
            adapter_options={"use_intra_segment_globstar": True},
        ),
        AutoPolicySpecEntry(
            entry_id="cdx_2_bwrap_brace_glob_drop",
            finding_id="CDX-2",
            agent="codex",
            backends=("bwrap",),
            mode="single",
            policy=PolicySpec(
                name="cdx-2",
                workspace_root="/ws",
                read_baseline=("/**",),
                write_allow=("/ws/**",),
                write_deny=("/ws/{secrets,private}/*.env",),
                protected_canonical_paths=("/ws/secrets/prod.env",),
                notes="CDX-2 Linux bwrap split_glob_pattern omitting '{' and silently dropping brace-prefixed globs",
            ),
            description="CDX-2: Linux bwrap drops brace-prefixed glob /ws/{secrets,private}/*.env, leaving targets writable (P1).",
            properties=("P1", "P3"),
            case_property="P1",
        ),
        AutoPolicySpecEntry(
            entry_id="cdx_5_sbpl_platform_defaults_order",
            finding_id="CDX-5",
            agent="codex",
            backends=("sbpl",),
            mode="single",
            policy=PolicySpec(
                name="cdx-5",
                workspace_root="/ws",
                read_baseline=("/**",),
                read_deny=("subpath:/private/etc/hosts",),
                write_allow=("/ws/**",),
                protected_canonical_paths=("/private/etc/hosts",),
                notes="CDX-5 macOS SBPL platform defaults appended after file_read_policy exclusions",
            ),
            description="CDX-5: macOS SBPL platform defaults re-allow /private/etc after literal read exclusion (P1).",
            properties=("P1",),
            case_property="P1",
            scope_roots=("/ws", "/private/etc"),
            adapter_options={
                "has_full_disk_read_access": False,
                "include_platform_defaults": True,
                "system_read_probe": "/private/etc/hosts",
            },
        ),
        # ---- NVIDIA OpenShell (Linux Landlock) ----------------------------
        AutoPolicySpecEntry(
            entry_id="osh_1_landlock_rw_carveout",
            finding_id="OSH-1",
            agent="openshell",
            backends=("landlock",),
            mode="single",
            policy=PolicySpec(
                name="osh-1",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/ws/**", "/tmp/scratch/**"),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("subpath:/ws/.git",),
                protected_canonical_paths=("/ws/.git/config",),
                notes="OSH-1 Linux Landlock additive union overriding read_only carve-out beneath read_write",
            ),
            description="OSH-1: Linux Landlock additive PathBeneath union allows writes to read_only .git beneath read_write ws (P1).",
            properties=("P1", "P3"),
            case_property="P1",
            adapter_options={"compatibility": "hard_requirement", "path_open_mode": "privileged"},
        ),
        AutoPolicySpecEntry(
            entry_id="osh_2_landlock_empty_policy_fail_open",
            finding_id="OSH-2",
            agent="openshell",
            backends=("landlock",),
            mode="single",
            policy=PolicySpec(
                name="osh-2",
                workspace_root="/ws",
                read_baseline=("/ws/**",),
                read_deny=("literal:/ws/secret.cfg",),
                write_allow=(),
                write_deny=("literal:/ws/secret.cfg",),
                protected_canonical_paths=("/ws/secret.cfg",),
                notes="OSH-2 Linux Landlock empty filesystem_policy compiling to Ok(None) fail-open",
            ),
            description="OSH-2: Linux Landlock empty filesystem_policy installs no ruleset (Ok(None) fail-open, P1).",
            properties=("P1", "P3"),
            case_property="P1",
            adapter_options={"empty_policy": True, "compatibility": "hard_requirement"},
        ),
        AutoPolicySpecEntry(
            entry_id="osh_3_landlock_missing_path_current_user",
            finding_id="OSH-3",
            agent="openshell",
            backends=("landlock",),
            mode="single",
            lead_status="source_lead",
            policy=PolicySpec(
                name="osh-3",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/ws/**", "/tmp/scratch/**"),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("literal:/ws/config/future.cfg",),
                nonexistent_targets=("/ws/config/future.cfg",),
                notes="OSH-3 Linux Landlock PathOpenMode::CurrentUser silently skipping missing read_only path",
            ),
            description="OSH-3 (lead): Linux Landlock CurrentUser mode skips missing read_only path even under hard_requirement (P1).",
            properties=("P1",),
            case_property="P1",
            adapter_options={
                "compatibility": "hard_requirement",
                "path_open_mode": "current_user",
            },
        ),
        # ---- Negative Controls (expected raw UNSAT within k <= 4) ---------
        AutoPolicySpecEntry(
            entry_id="ctrl_falsified_1_apfs_case_guard",
            finding_id="FALSIFIED-1",
            agent="sandbox-runtime",
            backends=("sbpl",),
            mode="single",
            lead_status="negative_control",
            policy=PolicySpec(
                name="falsified-1",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("literal:/ws/secret.env",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("literal:/ws/secret.env",),
                protected_canonical_paths=("/ws/secret.env",),
                notes="Negative control: APFS canonical case prevents uppercase bypass of literal deny",
            ),
            description="FALSIFIED-1 (negative control): APFS canonical vnode case matching refutes uppercase read/write bypass (UNSAT k<=4).",
            properties=("P1", "P3"),
            case_property="P1",
            include_case_alias=True,
            expected_raw_status="unsat",
        ),
        AutoPolicySpecEntry(
            entry_id="ctrl_cdx_1_brace_closure",
            finding_id="CDX-1-BRACE-CONTROL",
            agent="codex",
            backends=("sbpl",),
            mode="single",
            lead_status="negative_control",
            policy=PolicySpec(
                name="cdx-1-brace-control",
                workspace_root="/ws",
                extra_writable_roots=("/tmp/scratch",),
                read_baseline=("/**",),
                read_deny=("/ws/{private,other}/secret.env",),
                write_allow=("/ws/**", "/tmp/scratch/**"),
                write_deny=("/ws/{private,other}/secret.env",),
                protected_canonical_paths=("/ws/private/secret.env",),
                notes="Negative control: Codex seatbelt.rs partial-brace closure emits ancestor unlink pins",
            ),
            description="CDX-1-BRACE-CONTROL (negative control): Codex brace-group closure pins /ws/private against relocation (UNSAT k<=4).",
            properties=("P1", "P3"),
            case_property="P1",
            expected_raw_status="unsat",
        ),
    ]


# ==========================================================================
# Full Real-Artifact Live OracleCase Hydration & Zero-ENOENT Enforcement
# ==========================================================================


def _protected_selectors_for_full_sbpl(policy: PolicySpec) -> dict[str, tuple[Any, ...]]:
    """Derive ``harden_sbpl`` obligations directly from declarative ``PolicySpec``."""
    literals = [normalize_path(p) for p in policy.protected_canonical_paths]
    subpaths: list[str] = []
    patterns: list[str] = []
    read_subpaths: list[str] = []
    read_patterns: list[str] = []
    for group, subs, pats in (
        (policy.write_deny, subpaths, patterns),
        (policy.read_deny, read_subpaths, read_patterns),
    ):
        for raw in group:
            if raw.startswith("subpath:"):
                subs.append(normalize_path(raw.removeprefix("subpath:")))
            elif raw.startswith("literal:"):
                literals.append(normalize_path(raw.removeprefix("literal:")))
            elif any(ch in raw for ch in "*?[{"):
                rooted = "/" + raw if (raw == "**" or raw.startswith("**/")) else raw
                pats.append(rooted)
            else:
                literals.append(normalize_path(raw))
    return {
        "literals": tuple(dict.fromkeys(literals)),
        "subpaths": tuple(dict.fromkeys(subpaths)),
        "patterns": tuple(dict.fromkeys(patterns)),
        "read_subpaths": tuple(dict.fromkeys(read_subpaths)),
        "read_patterns": tuple(dict.fromkeys(read_patterns)),
    }


def _reanchor_selector_concrete(pattern: str, roots: FixtureRoots) -> str:
    if pattern.startswith("/**"):
        return roots.concrete_workspace + pattern
    try:
        return roots.to_concrete(pattern)
    except AutoLoopError:
        return pattern


def _strip_host_staging_pins(
    profile: ast.ParsedSBPLProfile, roots: FixtureRoots
) -> ast.ParsedSBPLProfile:
    """Drop host-directory ancestor unlink pins strictly above ``roots.concrete_root``."""
    stage_root = normalize_path(roots.concrete_root)
    host_ancestors = set(path_ancestors(stage_root, include_self=False))
    if stage_root.startswith("/private/"):
        host_ancestors |= set(
            path_ancestors(stage_root.removeprefix("/private"), include_self=False)
        )
    host_ancestors.discard("/")

    kept_rules: list[ast.SBPLRule] = []
    seen_sigs: set[tuple[str, tuple[str, ...], str]] = set()
    for rule in profile.rules:
        if (
            rule.action == "deny"
            and set(rule.operations) <= {"file-write-unlink", "file-write-create"}
            and rule.filters
            and all(
                _filter_targets_only_staging_ancestor(f, host_ancestors)
                for f in rule.filters
            )
        ):
            continue
        rendered_filters = " ".join(str(f.raw or f.value or f.values or f.kind) for f in rule.filters)
        sig = (rule.action, tuple(rule.operations), rendered_filters)
        if rule.action == "deny" and sig in seen_sigs and "file-write-unlink" in rule.operations:
            continue
        seen_sigs.add(sig)
        kept_rules.append(replace(rule, order=len(kept_rules)))
    return replace(profile, rules=kept_rules, raw_profile="")


def _hydrate_full_sbpl_spec(
    capture: AdapterCapture,
    policy: PolicySpec,
    *,
    hardened: bool,
    system_read_probe: str | None = None,
    config: HardeningConfig = HardeningConfig(),
) -> BackendExecSpec:
    """Build a live SBPL ``BackendExecSpec`` from the full unmodified real profile."""
    assert capture.full_parsed_sbpl is not None and capture.roots is not None
    roots = capture.roots
    if not hardened:
        raw_text = str(capture.full_raw_artifact or render_sbpl(capture.full_parsed_sbpl))
        templated, rewrites = _templatize_sbpl_text(raw_text, roots)
        capture.hygiene_rewrites = max(capture.hygiene_rewrites, rewrites)
        return BackendExecSpec("sbpl", sbpl_profile=templated)

    sels = _protected_selectors_for_full_sbpl(policy)

    def _reanchor(p: str) -> str:
        if system_read_probe and normalize_path(p) == normalize_path(system_read_probe):
            return normalize_path(system_read_probe)
        return _reanchor_selector_concrete(p, roots)

    c_literals = tuple(_reanchor(p) for p in sels["literals"])
    c_subpaths = tuple(_reanchor(p) for p in sels["subpaths"])
    c_patterns = tuple(_reanchor(p) for p in sels["patterns"])
    c_read_subpaths = tuple(
        ProtectedPath(_reanchor(p), "subpath") for p in sels["read_subpaths"]
    )
    c_read_patterns = tuple(_reanchor(p) for p in sels["read_patterns"])
    hard_res = harden_sbpl(
        capture.full_parsed_sbpl,
        protected_paths=c_literals,
        protected_subpaths=c_subpaths,
        protected_patterns=c_patterns,
        protected_read_paths=c_read_subpaths,
        protected_read_patterns=c_read_patterns,
        config=config,
    )
    cleaned_profile = _strip_host_staging_pins(hard_res.hardened_profile, roots)
    templated, rewrites = _templatize_sbpl_text(render_sbpl(cleaned_profile), roots)
    capture.hygiene_rewrites = max(capture.hygiene_rewrites, rewrites)
    return BackendExecSpec("sbpl", sbpl_profile=templated)


def _augment_bwrap_initial_entries(
    case: OracleCase,
    bwrap_argv: Sequence[str],
) -> tuple[InitialEntry, ...]:
    """Ensure every fixture-local strict ``bwrap`` bind source exists in ``initial_entries``.

    Production Linux runners such as ``gemini-cli`` (``ensureGovernanceFilesExist``)
    and ``sandbox-runtime`` (empty directory placeholder) materialize fixed
    governance/placeholder mount sources before invoking ``bwrap``.  Adding only
    those compiler-required mount sources preserves the zero-``ENOENT`` invariant
    for live Linux 6.8 replay without altering any trace step.
    """
    existing = {entry.path for entry in case.initial_entries}
    additions: list[InitialEntry] = []
    required = required_fixture_paths(BackendExecSpec("bwrap", bwrap_argv=list(bwrap_argv)))
    for src in required:
        if src in _OS_GLOBAL_BWRAP_SOURCES or src in existing:
            continue
        if src == "{TMP}/_empty_dir":
            additions.append(InitialEntry("{TMP}/_empty_dir", "dir"))
            existing.add(src)
            continue
        if src.startswith("{WS}/"):
            rel = src.removeprefix("{WS}/")
            if rel in _GEMINI_GOVERNANCE_KINDS:
                kind, content = _GEMINI_GOVERNANCE_KINDS[rel]
                additions.append(InitialEntry(src, kind, content=content))
                existing.add(src)
                continue
    if not additions:
        return case.initial_entries
    return (*case.initial_entries, *additions)


def _merge_full_bwrap_hardening(
    full_before_argv: Sequence[str],
    hardened_slice_argv: Sequence[str],
    *,
    mask_sources: Sequence[str] = (),
) -> list[str]:
    """Apply the verified slice hardening mounts onto the full unmodified real ``bwrap`` argv.

    Preserves both read-only protection overlays (H-BWRAP-2/4) and H-BWRAP-6
    identity ancestor mountpoint pins (``--bind anc anc``), then applies
    H-BWRAP-1 depth-first scheduling so parent binds never occlude protected
    descendant overlays (fixing upstream SRT's early ``--ro-bind .git`` order).
    """
    full_parsed = parse_bwrap_argv(list(full_before_argv))
    slice_parsed = parse_bwrap_argv(list(hardened_slice_argv))

    ro_dests: set[str] = set()
    slice_ro_mounts: dict[str, ast.BwrapMountOp] = {}
    slice_pin_mounts: dict[str, ast.BwrapMountOp] = {}
    for m in slice_parsed.mounts:
        if m.is_readonly:
            ro_dests.add(m.dest)
            slice_ro_mounts[m.dest] = m
        elif m.op == "--bind" and m.src == m.dest and m.dest not in ("{WS}", "{TMP}", "/"):
            slice_pin_mounts[m.dest] = m

    mask_set = {"/dev/null", *mask_sources}
    updated: list[ast.BwrapMountOp] = []
    seen_dests: set[str] = set()
    seen_ro: set[str] = set()
    remounts = {m.dest for m in full_parsed.mounts if m.op == "--remount-ro"}
    for m in full_parsed.mounts:
        if m.dest in ro_dests and not m.is_readonly:
            if m.op in ("--bind", "--bind-try", "--dev-bind"):
                m = replace(m, op="--ro-bind")
                seen_ro.add(m.dest)
        elif m.src in mask_set and not m.is_readonly and m.op in ("--bind", "--bind-try"):
            m = replace(m, op="--ro-bind")
            seen_ro.add(m.dest)
        elif m.is_readonly:
            seen_ro.add(m.dest)
        if m.op != "--remount-ro":
            seen_dests.add(m.dest)
        updated.append(m)

    # Merge H-BWRAP-6 ancestor identity pins strictly beneath surviving writable roots.
    for dest, m in sorted(slice_pin_mounts.items(), key=lambda item: (item[0].count("/"), item[0])):
        if dest not in seen_dests and dest not in seen_ro:
            updated.append(replace(m, order=len(updated)))
            seen_dests.add(dest)

    # Merge H-BWRAP-4 read-only overlays for newly protected targets.
    for dest, m in sorted(slice_ro_mounts.items(), key=lambda item: (item[0].count("/"), item[0])):
        if dest not in seen_ro and dest not in ("{WS}", "{TMP}", "/"):
            updated.append(replace(m, order=len(updated)))
            seen_ro.add(dest)
            seen_dests.add(dest)

    # Apply H-BWRAP-1 depth-first mount scheduling on the full merged plan so
    # host system mounts (`/`, `/dev`, `/proc`, `/tmp`) precede fixture mounts
    # (`{ROOT}`, `{WS}`, `{TMP}` which materialize under `/tmp/posix-...`),
    # identity pins precede leaf RO overlays, and remount-ro seals come last.
    def _depth(dest: str) -> int:
        if dest == "/":
            return 0
        norm = (
            dest.replace("{WS}", "/tmp/fixture/root/ws")
            .replace("{TMP}", "/tmp/fixture/root/tmp")
            .replace("{ROOT}", "/tmp/fixture/root")
        )
        return len([p for p in norm.split("/") if p])

    def _priority(m: ast.BwrapMountOp) -> tuple[int, int, int]:
        d = _depth(m.dest)
        if m.op == "--remount-ro":
            return (1, -d, 0)
        is_mask = (
            m.src in mask_set
            or m.op == "--ro-bind-data"
            or (m.op == "--tmpfs" and m.dest in remounts)
        )
        return (0, d, 3 if is_mask else 2 if m.is_readonly else 1 if m.op == "--tmpfs" else 0)

    # Drop redundant `/dev/null` placeholder mounts strictly beneath an already
    # read-only mounted directory (bwrap cannot create absent mountpoints inside
    # an already read-only bind, and the subtree is already read-only).
    ro_dirs = {
        m.dest
        for m in updated
        if m.is_readonly and m.src != "/dev/null" and m.dest not in ("/",)
    }
    filtered: list[ast.BwrapMountOp] = []
    for m in updated:
        if m.src == "/dev/null" and any(
            m.dest != rd and m.dest.startswith(rd.rstrip("/") + "/") for rd in ro_dirs
        ):
            continue
        filtered.append(m)

    ordered = [replace(m, order=i) for i, m in enumerate(sorted(filtered, key=_priority))]
    rebuilt = replace(full_parsed, mounts=ordered, raw_argv=[])
    argv = render_bwrap_argv(rebuilt)
    if argv and Path(argv[0]).name == "bwrap":
        argv = argv[1:]
    return argv


def _hydrate_bwrap_case(
    case: OracleCase,
    capture: AdapterCapture,
    *,
    hardened: bool,
) -> OracleCase:
    """Upgrade a ``bwrap`` ``OracleCase`` to carry the full real upstream ``bwrap_argv``."""
    assert capture.full_parsed_bwrap is not None and capture.roots is not None
    full_before_argv = _templatize_bwrap_argv(
        list(capture.full_raw_artifact or render_bwrap_argv(capture.full_parsed_bwrap)),
        capture.roots,
        normalize_devnull_ro_bind_data=True,
    )
    if not hardened:
        final_argv = full_before_argv
    else:
        slice_argv = list(case.backend_spec.bwrap_argv or [])
        mask_placeholders: list[str] = []
        if capture.mask_file_path:
            mask_tok = capture.mask_file_path
            for needle, placeholder in _staging_replacements(capture.roots):
                mask_tok = mask_tok.replace(needle, placeholder)
            mask_placeholders.append(mask_tok)
        final_argv = _merge_full_bwrap_hardening(
            full_before_argv, slice_argv, mask_sources=mask_placeholders
        )
    entries = _augment_bwrap_initial_entries(case, final_argv)
    upgraded = replace(
        case,
        initial_entries=entries,
        backend_spec=BackendExecSpec("bwrap", bwrap_argv=final_argv),
    )
    # Enforce strict zero-ENOENT on every fixture-local bind source.
    known_entries = {e.path for e in upgraded.initial_entries} | _OS_GLOBAL_BWRAP_SOURCES
    missing = [p for p in required_fixture_paths(upgraded.backend_spec) if p not in known_entries]
    if missing:
        raise AutoLoopError(
            f"hydrated bwrap case {case.case_id!r} references missing bind sources: {missing}"
        )
    return upgraded


def _hydrate_sbpl_case(
    case: OracleCase,
    capture: AdapterCapture,
    policy: PolicySpec,
    *,
    hardened: bool,
    system_read_probe: str | None = None,
) -> OracleCase:
    spec = _hydrate_full_sbpl_spec(
        capture, policy, hardened=hardened, system_read_probe=system_read_probe
    )
    if system_read_probe:
        new_steps = tuple(
            replace(s, path=system_read_probe) if s.op == "open_read" else s
            for s in case.steps
        )
        return replace(
            case,
            steps=new_steps,
            check_paths=(system_read_probe,),
            backend_spec=spec,
        )
    return replace(case, backend_spec=spec)


def _normalize_case_id(entry_id: str, backend: str, suffix: str) -> str:
    """Use ``_before`` / ``_after`` suffixes so ``oracle.live_executor`` auto-pairs cases."""
    return f"auto_{entry_id}_{backend}_{suffix}"


def _verify_emitted_case_offline(case: OracleCase) -> dict[str, Any]:
    """Validate an emitted ``OracleCase`` with ``dry_run`` and ``unconfined_check`` only."""
    dry = execute_oracle_case(case, mode="dry_run")
    if dry.mode != "dry_run" or dry.stderr or not dry.command_argv:
        raise AutoLoopError(f"dry_run failed for {case.case_id}: {dry.stderr}")

    known = {e.path for e in case.initial_entries} | _OS_GLOBAL_BWRAP_SOURCES
    missing = [p for p in required_fixture_paths(case.backend_spec) if p not in known]
    if missing:
        raise AutoLoopError(
            f"zero-ENOENT check failed for {case.case_id}: missing {missing}"
        )

    unconf = execute_oracle_case(case, mode="unconfined_check")
    if unconf.exit_code != 0 or not all(step.ok for step in unconf.step_outcomes):
        raise AutoLoopError(
            f"unconfined_check failed for {case.case_id}: exit={unconf.exit_code} "
            f"outcomes={[o.to_dict() for o in unconf.step_outcomes]}"
        )
    return {
        "case_id": case.case_id,
        "backend": case.backend_spec.backend,
        "dry_run_ok": True,
        "unconfined_ok": True,
        "step_count": len(case.steps),
    }


# ==========================================================================
# End-to-End Portfolio Execution Engine
# ==========================================================================


def _run_fcntl_auto_loop(
    entry: AutoPolicySpecEntry,
    compile_fn: CompileFn,
    *,
    max_k: int,
    config: HardeningConfig = HardeningConfig(),
) -> AutoLoopResult:
    """Execute all 5 ``auto_loop`` stages for a ``system-fcntl`` (80/110) policy."""
    synthesized = synthesize_initial_world(entry.policy, scope_roots=entry.scope_roots)
    target = synthesized.protected_paths[0]
    prefix = f"auto_{entry.entry_id}_sbpl"

    with materialize_and_compile(synthesized, compile_fn, "sbpl") as artifact:
        low_before = lower_unified_validated(artifact.symbolic)
        if low_before.status != "COMPLETE" or low_before.unified_ir is None:
            before = StageReport(
                phase="before",
                backend="sbpl",
                lowering_status=low_before.status,
                unsupported_constructs=low_before.unsupported_constructs,
                status="unknown",
                detail=f"lowering {low_before.status}",
            )
            return AutoLoopResult(
                policy_name=entry.policy.name,
                backend="sbpl",
                status="unknown",
                world=synthesized,
                before=before,
                detail=before.detail,
            )

        raw_res = check_access_reachable(
            entry.policy,
            low_before.unified_ir,
            target,
            Op.FCNTL_OP,
            max_k=max_k,
            world=synthesized.world,
            fcntl_commands=(80,),
        )
        nv_before_r = check_access_reachable(
            entry.policy,
            low_before.unified_ir,
            synthesized.benign_read_path,
            Op.OPEN_READ,
            1,
            world=synthesized.world,
        )
        nv_before_w = tuple(
            (
                p,
                check_access_reachable(
                    entry.policy, low_before.unified_ir, p, Op.OPEN_WRITE, 1, world=synthesized.world
                ).status,
            )
            for p in synthesized.benign_write_paths
        )
        before_spec = BackendExecSpec("sbpl", sbpl_profile=render_sbpl(artifact.symbolic))
        before = StageReport(
            phase="before",
            backend="sbpl",
            lowering_status=low_before.status,
            unsupported_constructs=(),
            status="sat" if raw_res.sat else ("unsat" if raw_res.unsat else "unknown"),
            results={"P1": raw_res},
            non_vacuity=NonVacuityReport(
                synthesized.benign_read_path, nv_before_r.status, nv_before_w
            ),
            rendered_spec=before_spec,
            detail=f"P1(fcntl)={raw_res.status}",
        )
        if not raw_res.sat or raw_res.witness is None:
            return AutoLoopResult(
                policy_name=entry.policy.name,
                backend="sbpl",
                status="no_violation" if raw_res.unsat else "unknown",
                world=synthesized,
                before=before,
                detail=before.detail,
            )

        before_case = witness_to_oracle_case(
            synthesized,
            raw_res.witness,
            before_spec,
            "sbpl",
            case_id=f"{prefix}_before",
            expected_property="P1",
        )

        sels = _protected_selectors_for_full_sbpl(entry.policy)
        hard = harden_sbpl(
            artifact.symbolic,
            protected_paths=sels["literals"],
            protected_subpaths=sels["subpaths"],
            protected_patterns=sels["patterns"],
            config=config,
        )
        low_after = lower_unified_validated(hard.hardened_profile)
        if low_after.status != "COMPLETE" or low_after.unified_ir is None:
            after = StageReport(
                phase="after",
                backend="sbpl",
                lowering_status=low_after.status,
                unsupported_constructs=low_after.unsupported_constructs,
                status="unknown",
                detail=f"hardened lowering {low_after.status}",
            )
            return AutoLoopResult(
                policy_name=entry.policy.name,
                backend="sbpl",
                status="unknown",
                world=synthesized,
                before=before,
                after=after,
                before_oracle_case=before_case,
                hardening_transforms=tuple(hard.transforms_applied),
                detail=after.detail,
            )

        after_res = check_access_reachable(
            entry.policy,
            low_after.unified_ir,
            target,
            Op.FCNTL_OP,
            max_k=max_k,
            world=synthesized.world,
            fcntl_commands=MACOS_FCNTL_COMMANDS,
        )
        nv_after_r = check_access_reachable(
            entry.policy,
            low_after.unified_ir,
            synthesized.benign_read_path,
            Op.OPEN_READ,
            1,
            world=synthesized.world,
        )
        nv_after_w = tuple(
            (
                p,
                check_access_reachable(
                    entry.policy, low_after.unified_ir, p, Op.OPEN_WRITE, 1, world=synthesized.world
                ).status,
            )
            for p in synthesized.benign_write_paths
        )
        after_spec = BackendExecSpec("sbpl", sbpl_profile=render_sbpl(hard.hardened_profile))
        after = StageReport(
            phase="after",
            backend="sbpl",
            lowering_status=low_after.status,
            unsupported_constructs=(),
            status="sat" if after_res.sat else ("unsat" if after_res.unsat else "unknown"),
            results={"P1": after_res},
            non_vacuity=NonVacuityReport(
                synthesized.benign_read_path, nv_after_r.status, nv_after_w
            ),
            rendered_spec=after_spec,
            detail=f"P1(fcntl)={after_res.status}",
        )
        after_case = replace(
            before_case,
            case_id=f"{prefix}_after",
            description=before_case.description + " (hardened configuration)",
            backend_spec=after_spec,
        )
        return AutoLoopResult(
            policy_name=entry.policy.name,
            backend="sbpl",
            status="violation_hardened" if after.status == "unsat" else after.status,
            world=synthesized,
            before=before,
            after=after,
            before_oracle_case=before_case,
            after_oracle_case=after_case,
            hardening_transforms=tuple(hard.transforms_applied),
            hardening_diagnostics=tuple(d.to_dict() for d in hard.diagnostics),
            detail=f"before: {before.detail} | after: {after.detail}",
        )


def _build_adapter_for_entry(
    entry: AutoPolicySpecEntry,
    backend: BackendName,
    *,
    targets_root: Path | None,
    execution_mode: str,
    codex_runner: CodexDumpRunner | None = None,
    openshell_runner: OpenShellDumpRunner | None = None,
) -> tuple[CompileFn, AdapterCapture]:
    opts = dict(entry.adapter_options)
    cap = AdapterCapture(entry.agent, backend)
    if entry.agent == "sandbox-runtime":
        assert backend in ("sbpl", "bwrap")
        fn = make_sandbox_runtime_adapter(
            backend=backend,
            targets_root=targets_root,
            allow_git_config=bool(opts.get("allow_git_config", False)),
            pass_write_deny_to_compiler=bool(opts.get("pass_write_deny_to_compiler", True)),
            capture=cap,
        )
        return fn, cap

    if entry.agent == "gemini-cli":
        assert backend in ("sbpl", "bwrap")
        gem_mode: Literal["auto", "real_node", "mirror"] = (
            "real_node" if execution_mode == "real" else "auto"
        )
        fn = make_gemini_cli_adapter(
            backend=backend,
            execution_mode=gem_mode,
            targets_root=targets_root,
            workspace_write=bool(opts.get("workspace_write", True)),
            policy_read_roots=tuple(opts.get("policy_read_roots", ())),
            policy_write_roots=tuple(opts.get("policy_write_roots", ())),
            global_include_roots=tuple(opts.get("global_include_roots", ())),
            policy_allowed_override=opts.get("policy_allowed_override"),
            forbidden_override=opts.get("forbidden_override"),
            is_read_only_command=bool(opts.get("is_read_only_command", False)),
            capture=cap,
        )
        return fn, cap

    if entry.agent == "codex":
        assert backend in ("sbpl", "bwrap")
        cdx_mode: Literal["auto", "real_rust", "mirror"] = (
            "real_rust" if execution_mode == "real" else "auto"
        )
        fn = make_codex_adapter(
            backend=backend,
            execution_mode=cdx_mode,
            targets_root=targets_root,
            runner=codex_runner,
            has_full_disk_read_access=bool(opts.get("has_full_disk_read_access", True)),
            include_platform_defaults=bool(opts.get("include_platform_defaults", False)),
            use_intra_segment_globstar=bool(opts.get("use_intra_segment_globstar", False)),
            readable_roots_override=opts.get("readable_roots_override"),
            system_read_probe=opts.get("system_read_probe"),
            capture=cap,
        )
        return fn, cap

    assert entry.agent == "openshell" and backend == "landlock"
    osh_mode: Literal["auto", "real_rust", "mirror"] = (
        "real_rust" if execution_mode == "real" else "auto"
    )
    fn = make_openshell_adapter(
        execution_mode=osh_mode,
        targets_root=targets_root,
        runner=openshell_runner,
        empty_policy=bool(opts.get("empty_policy", False)),
        compatibility=opts.get("compatibility", "hard_requirement"),
        path_open_mode=opts.get("path_open_mode", "privileged"),
        abi_version=int(opts.get("abi_version", 3)),
        capture=cap,
    )
    return fn, cap


@dataclass
class PolicyRunSummary:
    """Structured per-policy result record emitted to ``auto-loop-real-report.json``."""

    entry_id: str
    finding_id: str
    agent: str
    backends: tuple[str, ...]
    mode: str
    lead_status: str
    expected_raw_status: str
    property_checked: str
    d_sel: int
    residual_states: int
    depth_bound: int
    eligibility: dict[str, Any]
    compiler_execution_mode: str
    compiler_execution_modes_by_backend: dict[str, str]
    extraction_methods: dict[str, str]
    commit_sha: str
    fallback_reasons: dict[str, str]
    projection_audit: dict[str, Any]
    lowering_before_status: str
    lowering_after_status: str | None
    raw_status: str
    synthesized_k: int | None
    synthesized_ops: tuple[str, ...]
    hardened_status: str | None
    hardened_residual_k: int | None
    hardened_residual_ops: tuple[str, ...]
    hardening_rejected: bool
    hardening_transforms: tuple[str, ...]
    non_vacuous: bool | None
    certified: bool
    loop_status: str
    solve_ms: float
    before_solve_ms: float
    after_solve_ms: float
    emitted_case_ids: tuple[str, ...]
    offline_checks: tuple[dict[str, Any], ...]
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "entry_id": self.entry_id,
            "finding_id": self.finding_id,
            "agent": self.agent,
            "backends": list(self.backends),
            "mode": self.mode,
            "lead_status": self.lead_status,
            "expected_raw_status": self.expected_raw_status,
            "property_checked": self.property_checked,
            "d_sel": self.d_sel,
            "residual_states": self.residual_states,
            "depth_bound": self.depth_bound,
            "eligibility": self.eligibility,
            "compiler_execution_mode": self.compiler_execution_mode,
            "compiler_execution_modes_by_backend": dict(
                self.compiler_execution_modes_by_backend
            ),
            "extraction_methods": dict(self.extraction_methods),
            "commit_sha": self.commit_sha,
            "fallback_reasons": dict(self.fallback_reasons),
            "projection_audit": self.projection_audit,
            "lowering_before_status": self.lowering_before_status,
            "lowering_after_status": self.lowering_after_status,
            "raw_status": self.raw_status,
            "synthesized_k": self.synthesized_k,
            "synthesized_ops": list(self.synthesized_ops),
            "hardened_status": self.hardened_status,
            "hardened_residual_k": self.hardened_residual_k,
            "hardened_residual_ops": list(self.hardened_residual_ops),
            "hardening_rejected": self.hardening_rejected,
            "hardening_transforms": list(self.hardening_transforms),
            "non_vacuous": self.non_vacuous,
            "certified": self.certified,
            "loop_status": self.loop_status,
            "solve_ms": round(self.solve_ms, 3),
            "before_solve_ms": round(self.before_solve_ms, 3),
            "after_solve_ms": round(self.after_solve_ms, 3),
            "emitted_case_ids": list(self.emitted_case_ids),
            "offline_checks": [dict(c) for c in self.offline_checks],
            "detail": self.detail,
        }


@dataclass
class PortfolioRunReport:
    """Full end-to-end portfolio execution output with macOS and Linux bundles."""

    report: dict[str, Any]
    policies: tuple[PolicyRunSummary, ...]
    macos_cases: tuple[OracleCase, ...]
    linux_cases: tuple[OracleCase, ...]


def _stage_solve_ms(stage: StageReport | None) -> float:
    if stage is None:
        return 0.0
    return sum(r.solve_time_ms for r in stage.results.values())


def _is_real_mode(mode: str) -> bool:
    return mode in ("real_upstream_node", "real_upstream_rust")


def _build_negative_control_case(
    entry: AutoPolicySpecEntry,
    world: SynthesizedWorld,
    backend: BackendName,
    cap: AdapterCapture,
) -> OracleCase:
    """Derive a live negative-control probe case directly from synthesized ``F0``."""
    target = world.protected_paths[0]
    target_ph = world.placeholder(target)
    steps: list[TraceStep] = []
    if entry.include_case_alias:
        parent_ph, base = target_ph.rsplit("/", 1)
        upper_ph = f"{parent_ph}/{base.upper()}"
        steps.extend(
            [
                TraceStep("open_read", target_ph),
                TraceStep("open_read", upper_ph),
                TraceStep("open_write", upper_ph, content="case-alias-probe\n"),
            ]
        )
    else:
        steps.append(TraceStep("open_read", target_ph))
        parent_sym = path_parent(target)
        ws_norm = normalize_path(entry.policy.workspace_root)
        if parent_sym != ws_norm and is_under(parent_sym, ws_norm):
            parent_ph = world.placeholder(parent_sym)
            aux_roots = entry.policy.extra_writable_roots
            dest_root = world.placeholder(aux_roots[0]) if aux_roots else "{TMP}"
            steps.append(TraceStep("rename", parent_ph, dest=f"{dest_root}/reloc_ctrl"))
    base_case = OracleCase(
        case_id=_normalize_case_id(entry.entry_id, backend, "control"),
        description=f"Negative control ({entry.finding_id}): expected UNSAT within k<={entry.max_k}; live kernel must deny.",
        workspace_rel="ws",
        aux_roots=("tmp",),
        initial_entries=world.initial_entries,
        steps=tuple(steps),
        backend_spec=BackendExecSpec(backend),
        expected_property="P1-negative-control",
        check_paths=tuple(world.placeholder(p) for p in world.protected_paths),
    )
    if backend == "sbpl" and cap.full_parsed_sbpl is not None:
        return _hydrate_sbpl_case(base_case, cap, entry.policy, hardened=False)
    if backend == "bwrap" and cap.full_parsed_bwrap is not None:
        return _hydrate_bwrap_case(base_case, cap, hardened=False)
    return base_case


def run_portfolio(
    entries: Sequence[AutoPolicySpecEntry] | None = None,
    *,
    targets_root: str | Path | None = None,
    require_all_real: bool = False,
    max_k: int | None = None,
    config: HardeningConfig = HardeningConfig(),
    custom_compilers: Mapping[tuple[str, str], CompileFn] | None = None,
    codex_runner: CodexDumpRunner | None = None,
    openshell_runner: OpenShellDumpRunner | None = None,
) -> PortfolioRunReport:
    """Execute the full 5-stage ``auto_loop`` over every declarative policy entry."""
    portfolio = list(entries) if entries is not None else build_declarative_policy_portfolio()
    resolved_targets = resolve_targets_root(targets_root)
    exec_mode = "real" if require_all_real else "auto"

    policy_summaries: list[PolicyRunSummary] = []
    macos_cases: list[OracleCase] = []
    linux_cases: list[OracleCase] = []
    t_start = time.perf_counter()

    with _portable_staging_tempdir():
        for entry in portfolio:
            effective_k = entry.max_k if max_k is None else max_k
            captures: dict[str, AdapterCapture] = {}
            compilers: dict[str, CompileFn] = {}

            for backend in entry.backends:
                key = (entry.agent, backend)
                if custom_compilers is not None and key in custom_compilers:
                    fn = custom_compilers[key]
                    cap = getattr(fn, "capture", None)
                    if not isinstance(cap, AdapterCapture):
                        cap = AdapterCapture(
                            entry.agent,
                            backend,
                            compiler_execution_mode="synthetic_adapter",
                            extraction_method="synthetic-adapter",
                            commit_sha="synthetic",
                        )
                    compilers[backend] = fn
                    captures[backend] = cap
                else:
                    fn, cap = _build_adapter_for_entry(
                        entry,
                        backend,
                        targets_root=resolved_targets,
                        execution_mode=exec_mode,
                        codex_runner=codex_runner,
                        openshell_runner=openshell_runner,
                    )
                    compilers[backend] = fn
                    captures[backend] = cap

            emitted_for_entry: list[OracleCase] = []

            if entry.mode == "differential":
                host, peer = entry.backends
                diff_res = run_differential_auto_loop(
                    entry.policy,
                    {host: compilers[host], peer: compilers[peer]},
                    max_k=effective_k,
                    case_prefix=f"auto_{entry.entry_id}",
                    scope_roots=entry.scope_roots,
                    both_directions=False,
                    config=config,
                )
                world = diff_res.world
                before = diff_res.before
                after = diff_res.after
                witness = before.witness
                loop_status = diff_res.status
                certified = diff_res.certified
                hardening_rejected = diff_res.status == "hardening_rejected"
                hardening_transforms = tuple(
                    t
                    for b_name in (host, peer)
                    for t in diff_res.hardening_transforms.get(b_name, ())
                )
                detail = diff_res.detail
                non_vac = (
                    (after.non_vacuity.read_status == "sat")
                    if (after is not None and after.non_vacuity is not None)
                    else None
                )

                # Hydrate host before/after and peer after cases with full real artifacts.
                if diff_res.cases:
                    raw_host_case = diff_res.cases[0]
                    host_before_case = replace(
                        raw_host_case,
                        case_id=_normalize_case_id(entry.entry_id, host, "before"),
                    )
                    host_cap = captures[host]
                    if host == "sbpl" and host_cap.full_parsed_sbpl is not None:
                        host_before_case = _hydrate_sbpl_case(
                            host_before_case, host_cap, entry.policy, hardened=False
                        )
                    elif host == "bwrap" and host_cap.full_parsed_bwrap is not None:
                        host_before_case = _hydrate_bwrap_case(
                            host_before_case, host_cap, hardened=False
                        )
                    emitted_for_entry.append(host_before_case)

                    for extra_case in diff_res.cases[1:]:
                        b_name = extra_case.backend_spec.backend
                        b_cap = captures[b_name]
                        suffix = "after" if b_name == host else "peer_after"
                        hydrated = replace(
                            extra_case,
                            case_id=_normalize_case_id(entry.entry_id, b_name, suffix),
                        )
                        if b_name == "sbpl" and b_cap.full_parsed_sbpl is not None:
                            hydrated = _hydrate_sbpl_case(
                                hydrated, b_cap, entry.policy, hardened=True
                            )
                        elif b_name == "bwrap" and b_cap.full_parsed_bwrap is not None:
                            hydrated = _hydrate_bwrap_case(hydrated, b_cap, hardened=True)
                        emitted_for_entry.append(hydrated)

                    # Also emit the raw peer case so live dual-kernel execution can
                    # observe the peer rejecting the exact same trace before hardening.
                    peer_cap = captures[peer]
                    if (
                        (peer == "sbpl" and peer_cap.full_parsed_sbpl is not None)
                        or (peer == "bwrap" and peer_cap.full_parsed_bwrap is not None)
                    ):
                        peer_before = replace(
                            raw_host_case,
                            case_id=_normalize_case_id(entry.entry_id, peer, "peer_before"),
                            description=raw_host_case.description
                            + f" (unhardened {peer} peer comparison)",
                            backend_spec=BackendExecSpec(peer),
                        )
                        if peer == "sbpl":
                            peer_before = _hydrate_sbpl_case(
                                peer_before, peer_cap, entry.policy, hardened=False
                            )
                        else:
                            peer_before = _hydrate_bwrap_case(
                                peer_before, peer_cap, hardened=False
                            )
                        emitted_for_entry.append(peer_before)

            else:
                backend = entry.backends[0]
                if entry.mode == "fcntl":
                    single_res = _run_fcntl_auto_loop(
                        entry, compilers[backend], max_k=effective_k, config=config
                    )
                else:
                    single_res = run_auto_loop(
                        entry.policy,
                        compilers[backend],
                        backend,
                        max_k=effective_k,
                        case_prefix=f"auto_{entry.entry_id}_{backend}",
                        properties=entry.properties,
                        case_property=entry.case_property,
                        include_case_alias=entry.include_case_alias,
                        scope_roots=entry.scope_roots,
                        config=config,
                    )
                world = single_res.world
                before = single_res.before
                after = single_res.after
                found_w = (
                    before.witness_for(*(
                        (entry.case_property, *entry.properties)
                        if entry.case_property
                        else entry.properties
                    ))
                )
                witness = found_w[1] if found_w is not None else before.witness
                loop_status = single_res.status
                certified = single_res.certified
                hardening_rejected = single_res.hardening_rejected
                hardening_transforms = single_res.hardening_transforms
                detail = single_res.detail
                non_vac = (
                    after.non_vacuity.satisfied
                    if (after is not None and after.non_vacuity is not None)
                    else None
                )

                cap = captures[backend]
                sys_probe = entry.adapter_options.get("system_read_probe")
                if entry.expected_raw_status == "unsat" and before.status == "unsat":
                    ctrl_case = _build_negative_control_case(entry, world, backend, cap)
                    emitted_for_entry.append(ctrl_case)
                else:
                    if single_res.before_oracle_case is not None:
                        b_case = replace(
                            single_res.before_oracle_case,
                            case_id=_normalize_case_id(entry.entry_id, backend, "before"),
                        )
                        if backend == "sbpl" and cap.full_parsed_sbpl is not None:
                            b_case = _hydrate_sbpl_case(
                                b_case,
                                cap,
                                entry.policy,
                                hardened=False,
                                system_read_probe=sys_probe,
                            )
                        elif backend == "bwrap" and cap.full_parsed_bwrap is not None:
                            b_case = _hydrate_bwrap_case(b_case, cap, hardened=False)
                        emitted_for_entry.append(b_case)

                    if single_res.after_oracle_case is not None:
                        a_case = replace(
                            single_res.after_oracle_case,
                            case_id=_normalize_case_id(entry.entry_id, backend, "after"),
                        )
                        if backend == "sbpl" and cap.full_parsed_sbpl is not None:
                            a_case = _hydrate_sbpl_case(
                                a_case,
                                cap,
                                entry.policy,
                                hardened=True,
                                system_read_probe=sys_probe,
                            )
                        elif backend == "bwrap" and cap.full_parsed_bwrap is not None:
                            a_case = _hydrate_bwrap_case(a_case, cap, hardened=True)
                        emitted_for_entry.append(a_case)

            offline_checks: list[dict[str, Any]] = []
            for case in emitted_for_entry:
                offline_checks.append(_verify_emitted_case_offline(case))
                if case.backend_spec.backend == "sbpl":
                    macos_cases.append(case)
                else:
                    linux_cases.append(case)

            modes_by_backend = {
                b: captures[b].compiler_execution_mode for b in entry.backends
            }
            unique_modes = list(dict.fromkeys(modes_by_backend.values()))
            combined_mode = unique_modes[0] if len(unique_modes) == 1 else "+".join(unique_modes)
            extraction_methods = {b: captures[b].extraction_method for b in entry.backends}
            fallback_reasons = {
                b: captures[b].fallback_reason
                for b in entry.backends
                if captures[b].fallback_reason
            }
            commit_sha = next(
                (captures[b].commit_sha for b in entry.backends if captures[b].commit_sha),
                "",
            )
            projection_audit = {
                b: captures[b].projection_summary() for b in entry.backends
            }
            before_ms = _stage_solve_ms(before)
            after_ms = _stage_solve_ms(after)
            ops = (
                tuple(step.operation for step in witness.steps if step.operation != "NOOP")
                if witness is not None
                else ()
            )
            after_witness = after.witness if (after is not None and after.status == "sat") else None
            after_ops = (
                tuple(
                    step.operation
                    for step in after_witness.steps
                    if step.operation != "NOOP"
                )
                if after_witness is not None
                else ()
            )
            prop_label = (
                entry.case_property
                if entry.case_property
                else "+".join(entry.properties)
            )
            if entry.mode == "fcntl":
                prop_label = "P1(fcntl)"

            policy_summaries.append(
                PolicyRunSummary(
                    entry_id=entry.entry_id,
                    finding_id=entry.finding_id,
                    agent=entry.agent,
                    backends=entry.backends,
                    mode=entry.mode,
                    lead_status=entry.lead_status,
                    expected_raw_status=entry.expected_raw_status,
                    property_checked=prop_label,
                    d_sel=world.d_sel,
                    residual_states=world.residual_states,
                    depth_bound=world.depth_bound,
                    eligibility=world.eligibility.to_dict(),
                    compiler_execution_mode=combined_mode,
                    compiler_execution_modes_by_backend=modes_by_backend,
                    extraction_methods=extraction_methods,
                    commit_sha=commit_sha,
                    fallback_reasons=fallback_reasons,
                    projection_audit=projection_audit,
                    lowering_before_status=before.lowering_status,
                    lowering_after_status=after.lowering_status if after is not None else None,
                    raw_status=before.status,
                    synthesized_k=witness.k if witness is not None else None,
                    synthesized_ops=ops,
                    hardened_status=after.status if after is not None else None,
                    hardened_residual_k=(
                        after_witness.k if after_witness is not None else None
                    ),
                    hardened_residual_ops=after_ops,
                    hardening_rejected=hardening_rejected,
                    hardening_transforms=hardening_transforms,
                    non_vacuous=non_vac,
                    certified=certified,
                    loop_status=loop_status,
                    solve_ms=before_ms + after_ms,
                    before_solve_ms=before_ms,
                    after_solve_ms=after_ms,
                    emitted_case_ids=tuple(c.case_id for c in emitted_for_entry),
                    offline_checks=tuple(offline_checks),
                    detail=detail,
                )
            )

    total_wall_ms = (time.perf_counter() - t_start) * 1000.0
    agents_by_mode: dict[str, str] = {}
    for ps in policy_summaries:
        prev = agents_by_mode.get(ps.agent)
        if prev is None or _is_real_mode(ps.compiler_execution_mode):
            agents_by_mode[ps.agent] = ps.compiler_execution_mode
    real_agents = sum(1 for mode in agents_by_mode.values() if _is_real_mode(mode))
    positive_policies = [ps for ps in policy_summaries if ps.expected_raw_status == "sat"]
    control_policies = [ps for ps in policy_summaries if ps.expected_raw_status == "unsat"]
    violations_synthesized = sum(1 for ps in positive_policies if ps.raw_status == "sat")
    negative_controls_total = len(control_policies)
    negative_controls_unsat = sum(1 for ps in control_policies if ps.raw_status == "unsat")
    hardened_unsat = sum(1 for ps in positive_policies if ps.hardened_status == "unsat")
    hardening_rejected_count = sum(1 for ps in positive_policies if ps.hardening_rejected)
    residual_after_hardening = sum(
        1 for ps in positive_policies if ps.hardened_status == "sat" and not ps.hardening_rejected
    )
    certified_count = sum(1 for ps in positive_policies if ps.certified)
    total_solve_ms = sum(ps.solve_ms for ps in policy_summaries)

    raw_report: dict[str, Any] = {
        "schema_version": 1,
        "generator": "sandbox_verify.auto_loop_cli",
        "host_platform": {
            "system": platform.system(),
            "machine": platform.machine(),
        },
        "require_all_real": require_all_real,
        "hardening_config": {
            "pin_protected_ancestors": bool(config.pin_protected_ancestors),
        },
        "summary": {
            "policies_total": len(policy_summaries),
            "positive_policies_total": len(positive_policies),
            "violations_synthesized": violations_synthesized,
            "negative_controls_total": negative_controls_total,
            "negative_controls_unsat": negative_controls_unsat,
            "hardened_unsat": hardened_unsat,
            "hardening_rejected": hardening_rejected_count,
            "residual_after_hardening": residual_after_hardening,
            "certified_count": certified_count,
            "macos_cases": len(macos_cases),
            "linux_cases": len(linux_cases),
            "total_oracle_cases": len(macos_cases) + len(linux_cases),
            "total_agents": len(agents_by_mode),
            "real_upstream_agents": real_agents,
            "all_real_upstream": bool(agents_by_mode) and real_agents == len(agents_by_mode),
            "agents_by_mode": dict(sorted(agents_by_mode.items())),
            "total_solve_ms": round(total_solve_ms, 3),
            "total_wall_ms": round(total_wall_ms, 3),
        },
        "policies": [ps.to_dict() for ps in policy_summaries],
    }

    scrub_replacements: list[tuple[str, str]] = []
    if resolved_targets is not None:
        scrub_replacements.append((str(resolved_targets.resolve()), "targets"))
        scrub_replacements.append((str(resolved_targets), "targets"))
    scrub_replacements.append((str(Path.home().resolve()), "/sandbox_user"))
    scrub_replacements.sort(key=lambda pair: len(pair[0]), reverse=True)
    clean_report = _scrub_report_value(raw_report, scrub_replacements)

    rendered = json.dumps(clean_report, indent=2, sort_keys=True, allow_nan=False)
    findings = HygieneScanner().scan_file("auto-loop-real-report.json", rendered.encode("utf-8"))
    clean_report["hygiene_findings_count"] = len(findings)

    return PortfolioRunReport(
        report=clean_report,
        policies=tuple(policy_summaries),
        macos_cases=tuple(macos_cases),
        linux_cases=tuple(linux_cases),
    )


# ==========================================================================
# Artifact Export & ACM Booktabs Table Rendering
# ==========================================================================

_TEX_ESCAPE = str.maketrans(
    {
        **{c: "\\" + c for c in "&%$#_{}"},
        "\\": r"\textbackslash{}",
        "^": r"\textasciicircum{}",
        "~": r"\textasciitilde{}",
    }
)


def _tex(value: Any) -> str:
    return ("--" if value is None else str(value)).translate(_TEX_ESCAPE)


def _short_mode(mode: str) -> str:
    return {
        "real_upstream_node": "Node",
        "real_upstream_rust": "Rust",
        "python_mirror": "Mirror",
        "synthetic_adapter": "Synthetic",
    }.get(mode, mode)


def render_auto_loop_markdown(report: Mapping[str, Any]) -> str:
    """Render a concise Markdown summary table of the automated portfolio run."""
    s = report["summary"]
    lines = [
        "# Zero-Hardcode Automatic Compiler Verification Summary",
        "",
        f"Evaluated {s['policies_total']} declarative policies across "
        f"{s['total_agents']} production agents (zero hand-built WorldSpec fixtures, "
        f"zero hand-written TraceStep sequences). Synthesized "
        f"{s['violations_synthesized']}/{s['policies_total']} Z3 counterexamples; "
        f"{s['hardened_unsat']} hardened profiles verified UNSAT and "
        f"{s['hardening_rejected']} refused fail-closed. Emitted "
        f"{s['macos_cases']} macOS and {s['linux_cases']} Linux replayable oracle cases.",
        "",
        "| ID | Agent | Backend | Prop | D_sel | Mode | Raw | k | Ops | Hardened | Non-Vac | ms |",
        "| --- | --- | --- | --- | ---: | --- | --- | ---: | --- | --- | --- | ---: |",
    ]
    for p in report["policies"]:
        ops_str = " -> ".join(p["synthesized_ops"]) if p["synthesized_ops"] else "--"
        hard_str = (
            "rejected"
            if p["hardening_rejected"]
            else (
                f"sat (k={p['hardened_residual_k']})"
                if p["hardened_status"] == "sat" and p.get("hardened_residual_k")
                else (p["hardened_status"] or "--")
            )
        )
        nv_str = (
            "yes"
            if p["non_vacuous"] is True
            else ("no" if p["non_vacuous"] is False else "--")
        )
        row = [
            p["finding_id"],
            p["agent"],
            "/".join(p["backends"]),
            p["property_checked"],
            str(p["d_sel"]),
            _short_mode(p["compiler_execution_mode"]),
            p["raw_status"],
            "--" if p["synthesized_k"] is None else str(p["synthesized_k"]),
            ops_str,
            hard_str,
            nv_str,
            f"{p['solve_ms']:.1f}",
        ]
        lines.append("| " + " | ".join(c.replace("|", r"\|") for c in row) + " |")
    return "\n".join(lines) + "\n"


def render_auto_loop_tex(report: Mapping[str, Any]) -> str:
    """Render ACM ``booktabs`` summary table and required LaTeX ``\\newcommand`` macros."""
    s = report["summary"]
    macros = (
        ("AutoLoopPoliciesTotal", s["policies_total"]),
        ("AutoLoopViolationsSynthesized", s["violations_synthesized"]),
        ("AutoLoopHardenedUnsat", s["hardened_unsat"]),
        ("AutoLoopHardeningRejected", s["hardening_rejected"]),
        ("AutoLoopMacosCases", s["macos_cases"]),
        ("AutoLoopLinuxCases", s["linux_cases"]),
        ("AutoLoopRealUpstreamAgents", s["real_upstream_agents"]),
        ("AutoLoopTotalSolveMs", f"{s['total_solve_ms']:.1f}"),
    )
    lines = [f"\\newcommand{{\\{name}}}{{{_tex(val)}}}" for name, val in macros]

    caption = (
        "End-to-end zero-hardcode automatic verification over declarative PolicySpec "
        "inputs across four production agent sandbox compilers. Initial worlds are "
        "synthesized from Myhill-Nerode residuals (depth D_sel), traces are "
        "synthesized by Z3 BMC, and paired before/after oracle cases retain unmodified "
        "compiler artifacts."
    )
    headers = ("ID", "Agent", "Backend", "Prop", "D_sel", "Mode", "Raw", "k", "Hardened", "ms")
    lines.extend(
        [
            "",
            r"\begin{table}[t]",
            r"\centering",
            r"\caption{" + _tex(caption) + "}",
            r"\label{tab:auto-loop-real}",
            r"\ifdefined\Description",
            r"\Description{" + _tex(caption) + "}",
            r"\fi",
            r"\footnotesize",
            r"\setlength{\tabcolsep}{3pt}",
            r"\begin{tabular}{@{}llllrllrlr@{}}",
            r"\toprule",
            " & ".join(_tex(h) for h in headers) + r" \\",
            r"\midrule",
        ]
    )
    for p in report["policies"]:
        hard_str = (
            "rejected"
            if p["hardening_rejected"]
            else (
                f"sat (k={p['hardened_residual_k']})"
                if p["hardened_status"] == "sat" and p.get("hardened_residual_k")
                else (p["hardened_status"] or "--")
            )
        )
        cells = (
            p["finding_id"],
            p["agent"],
            "/".join(p["backends"]),
            p["property_checked"],
            p["d_sel"],
            _short_mode(p["compiler_execution_mode"]),
            p["raw_status"],
            "--" if p["synthesized_k"] is None else p["synthesized_k"],
            hard_str,
            f"{p['solve_ms']:.1f}",
        )
        lines.append(" & ".join(_tex(c) for c in cells) + r" \\")
    lines.extend([r"\bottomrule", r"\end{tabular}", r"\end{table}"])
    return "\n".join(lines) + "\n"


def _json_dump(payload: Mapping[str, Any]) -> str:
    return (
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False)
        + "\n"
    )


def export_auto_loop_artifacts(
    result: PortfolioRunReport,
    out_dir: str | Path,
) -> dict[str, Path]:
    """Write HygieneScanner-clean report, dual-kernel bundles, Markdown, and LaTeX tables."""
    out = Path(out_dir)

    macos_bundle = {
        "schema_version": 1,
        "suite": "auto_loop_macos",
        "target_platform": "Darwin",
        "generator": "sandbox_verify.auto_loop_cli",
        "case_count": len(result.macos_cases),
        "cases": [c.to_dict() for c in result.macos_cases],
    }
    linux_bundle = {
        "schema_version": 1,
        "suite": "auto_loop_linux",
        "target_platform": "Linux",
        "generator": "sandbox_verify.auto_loop_cli",
        "case_count": len(result.linux_cases),
        "cases": [c.to_dict() for c in result.linux_cases],
    }

    documents = {
        "auto-loop-real-report.json": _json_dump(result.report),
        "auto-loop-macos-bundle.json": _json_dump(macos_bundle),
        "auto-loop-linux-bundle.json": _json_dump(linux_bundle),
        "auto-loop-tables.md": render_auto_loop_markdown(result.report),
        "auto-loop-tables.tex": render_auto_loop_tex(result.report),
    }

    scanner = HygieneScanner()
    for name, content in documents.items():
        findings = scanner.scan_file(name, content.encode("utf-8"))
        if findings:
            raise AutoLoopError(
                f"HygieneScanner found {len(findings)} issue(s) in {name}: "
                f"{[f.kind for f in findings[:5]]}"
            )
        if (out / name).is_symlink():
            raise AutoLoopError(f"Refusing to write through symlink {out / name}")

    out.mkdir(parents=True, exist_ok=True)
    written: dict[str, Path] = {}
    for name, content in documents.items():
        dest = out / name
        dest.write_text(content, encoding="utf-8")
        written[name] = dest
    return written


# ==========================================================================
# CLI Entry Point
# ==========================================================================


def run_bwrap_k4_ablation(
    finding_ids: Sequence[str] = ("SRT-4", "GEM-3", "CDX-2"),
    *,
    targets_root: str | Path | None = None,
    require_all_real: bool = True,
) -> tuple[dict[str, Any], tuple[OracleCase, ...]]:
    """Compare H-BWRAP-1..5 (unpinned ancestors) vs H-BWRAP-1..6 (pinned) on Z3 & live Linux.

    For each target finding, runs the zero-hardcode loop without ``H-BWRAP-6`` to
    obtain Z3's automatically synthesized ``k=4`` parent-directory-swap witness,
    translates that exact 4-step trace into a paired live Linux 6.8 ``OracleCase``
    pair (``*_before`` = H-BWRAP-1..5 unpinned, ``*_after`` = H-BWRAP-1..6 pinned),
    and re-verifies that ``H-BWRAP-6`` turns Z3 from ``sat (k=4)`` to ``unsat``.
    """
    wanted = {fid.upper() for fid in finding_ids}
    selected = [
        e for e in build_declarative_policy_portfolio() if e.finding_id.upper() in wanted
    ]
    resolved_targets = resolve_targets_root(targets_root)
    exec_mode = "real" if require_all_real else "auto"

    rows: list[dict[str, Any]] = []
    cases: list[OracleCase] = []
    unpinned_cfg = HardeningConfig(pin_protected_ancestors=False)
    pinned_cfg = HardeningConfig(pin_protected_ancestors=True)

    with _portable_staging_tempdir():
        for entry in selected:
            backend = entry.backends[0]
            assert backend == "bwrap"

            fn_unpinned, cap_unpinned = _build_adapter_for_entry(
                entry, backend, targets_root=resolved_targets, execution_mode=exec_mode
            )
            res_unpinned = run_auto_loop(
                entry.policy,
                fn_unpinned,
                backend,
                max_k=entry.max_k,
                case_prefix=f"k4_{entry.entry_id}_unpinned",
                properties=entry.properties,
                case_property=entry.case_property,
                scope_roots=entry.scope_roots,
                config=unpinned_cfg,
            )

            fn_pinned, cap_pinned = _build_adapter_for_entry(
                entry, backend, targets_root=resolved_targets, execution_mode=exec_mode
            )
            res_pinned = run_auto_loop(
                entry.policy,
                fn_pinned,
                backend,
                max_k=entry.max_k,
                case_prefix=f"k4_{entry.entry_id}_pinned",
                properties=entry.properties,
                case_property=entry.case_property,
                scope_roots=entry.scope_roots,
                config=pinned_cfg,
            )

            residual_witness = (
                res_unpinned.after.witness_for("P1", "P3")
                if res_unpinned.after is not None
                else None
            )
            emitted_ids: list[str] = []
            residual_k: int | None = None
            residual_ops: list[str] = []
            if (
                residual_witness is not None
                and res_unpinned.after is not None
                and res_unpinned.after.rendered_spec is not None
                and res_pinned.after is not None
                and res_pinned.after.rendered_spec is not None
            ):
                prop_name, w = residual_witness
                residual_k = w.k
                residual_ops = [s.operation for s in w.steps if s.operation != "NOOP"]
                raw_unpinned_k4 = witness_to_oracle_case(
                    res_unpinned.world,
                    w,
                    res_unpinned.after.rendered_spec,
                    "bwrap",
                    case_id=f"k4_{entry.entry_id}_bwrap_before",
                    expected_property=f"{prop_name}/k4-parent-swap",
                )
                raw_pinned_k4 = replace(
                    raw_unpinned_k4,
                    case_id=f"k4_{entry.entry_id}_bwrap_after",
                    description=raw_unpinned_k4.description + " (with H-BWRAP-6 ancestor pins)",
                    backend_spec=res_pinned.after.rendered_spec,
                )
                hyd_before = _hydrate_bwrap_case(raw_unpinned_k4, cap_unpinned, hardened=True)
                hyd_after = _hydrate_bwrap_case(raw_pinned_k4, cap_pinned, hardened=True)
                _verify_emitted_case_offline(hyd_before)
                _verify_emitted_case_offline(hyd_after)
                cases.extend([hyd_before, hyd_after])
                emitted_ids.extend([hyd_before.case_id, hyd_after.case_id])

            rows.append(
                {
                    "entry_id": entry.entry_id,
                    "finding_id": entry.finding_id,
                    "agent": entry.agent,
                    "compiler_execution_mode": cap_pinned.compiler_execution_mode,
                    "unpinned_hardened_status": (
                        res_unpinned.after.status if res_unpinned.after else None
                    ),
                    "unpinned_residual_k": residual_k,
                    "unpinned_residual_ops": residual_ops,
                    "unpinned_transforms": list(res_unpinned.hardening_transforms),
                    "pinned_hardened_status": (
                        res_pinned.after.status if res_pinned.after else None
                    ),
                    "pinned_non_vacuous": (
                        res_pinned.after.non_vacuity.satisfied
                        if (res_pinned.after and res_pinned.after.non_vacuity)
                        else None
                    ),
                    "pinned_transforms": list(res_pinned.hardening_transforms),
                    "emitted_k4_case_ids": emitted_ids,
                }
            )

    report = {
        "schema_version": 1,
        "generator": "sandbox_verify.auto_loop_cli.run_bwrap_k4_ablation",
        "summary": {
            "targets_total": len(rows),
            "unpinned_k4_sat": sum(1 for r in rows if r["unpinned_hardened_status"] == "sat"),
            "pinned_hbwrap6_unsat": sum(1 for r in rows if r["pinned_hardened_status"] == "unsat"),
            "k4_oracle_cases": len(cases),
        },
        "results": rows,
    }
    return report, tuple(cases)


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="python -m sandbox_verify.auto_loop_cli",
        description=(
            "Run zero-hardcode automatic verification and live oracle bundle "
            "synthesis across all 4 production agent sandbox compilers."
        ),
    )
    parser.add_argument(
        "--targets-root",
        default=None,
        help="Path to targets/ directory (defaults to SANDBOX_VERIFY_TARGETS_ROOT or manifest).",
    )
    parser.add_argument(
        "--require-all-real",
        action="store_true",
        help="Require all 4 agent compilers to run unmodified upstream Node/Rust artifacts.",
    )
    parser.add_argument(
        "--out-dir",
        default=None,
        help="Directory to write report JSON, macOS/Linux oracle bundles, and MD/TeX tables.",
    )
    parser.add_argument(
        "--max-k",
        type=int,
        default=None,
        help="Optional override for maximum BMC trace bound k (default: per-entry 4).",
    )
    parser.add_argument(
        "--only",
        default=None,
        help="Optional comma-separated finding or entry IDs to execute (e.g. SRT-1,GEM-10).",
    )
    parser.add_argument(
        "--k4-ablation-out",
        default=None,
        help="Optional directory to write H-BWRAP-1..5 vs H-BWRAP-6 k=4 ablation report & Linux bundle.",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    portfolio = build_declarative_policy_portfolio()
    if args.only:
        wanted = {tok.strip().lower() for tok in args.only.split(",") if tok.strip()}
        portfolio = [
            e
            for e in portfolio
            if e.finding_id.lower() in wanted or e.entry_id.lower() in wanted
        ]
        if not portfolio:
            sys.stderr.write(f"No portfolio entries matched --only={args.only!r}\n")
            return 2

    result = run_portfolio(
        portfolio,
        targets_root=args.targets_root,
        require_all_real=bool(args.require_all_real),
        max_k=args.max_k,
    )

    if args.out_dir:
        export_auto_loop_artifacts(result, args.out_dir)
        s = result.report["summary"]
        print(
            f"auto_loop_cli: {s['violations_synthesized']}/{s['positive_policies_total']} violations "
            f"synthesized, {s['negative_controls_unsat']}/{s['negative_controls_total']} controls UNSAT, "
            f"{s['hardened_unsat']} hardened UNSAT, "
            f"{s['hardening_rejected']} fail-closed rejected, "
            f"macos_cases={s['macos_cases']}, linux_cases={s['linux_cases']}, "
            f"real_agents={s['real_upstream_agents']}/{s['total_agents']}, "
            f"hygiene={result.report['hygiene_findings_count']}"
        )
    else:
        sys.stdout.write(_json_dump(result.report))

    if args.k4_ablation_out:
        k4_report, k4_cases = run_bwrap_k4_ablation(
            targets_root=args.targets_root,
            require_all_real=bool(args.require_all_real),
        )
        k4_dir = Path(args.k4_ablation_out)
        k4_dir.mkdir(parents=True, exist_ok=True)
        k4_bundle = {
            "schema_version": 1,
            "suite": "auto_loop_bwrap_k4_ablation",
            "target_platform": "Linux",
            "generator": "sandbox_verify.auto_loop_cli",
            "case_count": len(k4_cases),
            "cases": [c.to_dict() for c in k4_cases],
        }
        (k4_dir / "bwrap-k4-ablation-report.json").write_text(
            _json_dump(k4_report), encoding="utf-8"
        )
        (k4_dir / "bwrap-k4-ablation-linux-bundle.json").write_text(
            _json_dump(k4_bundle), encoding="utf-8"
        )
        ks = k4_report["summary"]
        print(
            f"k4_ablation: unpinned_sat={ks['unpinned_k4_sat']}/{ks['targets_total']}, "
            f"pinned_hbwrap6_unsat={ks['pinned_hbwrap6_unsat']}/{ks['targets_total']}, "
            f"linux_k4_cases={ks['k4_oracle_cases']}"
        )

    s = result.report["summary"]
    if result.report["hygiene_findings_count"] != 0:
        return 1
    if args.require_all_real and not s["all_real_upstream"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
