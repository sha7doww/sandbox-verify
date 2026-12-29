"""Real-compiler OSS policy evaluation, Landlock Theorem 7.24 decomposition, and live bundles.

Only the scanner touches pinned checkouts under ``targets/oss-corpus/``, strictly
read-only without opening any file. All four unmodified upstream policy compilers
(``sandbox-runtime``, ``gemini-cli``, ``codex``, ``openshell``) are invoked on
private ephemeral directory skeletons replicating each repository's relevant
paths, keeping all pinned checkouts untouched.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import platform
import re
from statistics import median
from tempfile import TemporaryDirectory
from typing import Iterable, Mapping, Sequence

from ..artifact.exporter import HygieneScanner
from ..auto_loop_cli import (
    _inline_sbpl_params,
    _path_variants,
    _sanitize_sbpl_hygiene,
    project_filesystem_sbpl,
)
from ..extractors import (
    AccessFs,
    BwrapMountOp,
    ExtractedLandlockProfile,
    LandlockRule,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    parse_bwrap_argv,
    parse_sbpl,
)
from ..extractors.codex import (
    CodexPolicyConfig,
    CodexWritableRootConfig,
    extract_codex_linux,
    extract_codex_macos,
    probe_codex_dump_binary,
)
from ..extractors.gemini_cli import (
    GeminiCLIConfig,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from ..extractors.openshell import (
    OpenShellPolicyConfig,
    extract_openshell_landlock,
    probe_openshell_dump_binary,
)
from ..extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)
from ..harden import (
    ProtectedPath,
    WorkspaceOperation,
    harden_bwrap,
    harden_landlock,
    harden_sbpl,
    operation_allowed,
    render_bwrap_argv,
    render_sbpl,
)
from ..harden.diagnostics import Profile
from ..ir.lowering import lower_unified_validated
from ..oracle.live_executor import execute_batch
from ..oracle.schema import BackendExecSpec, InitialEntry, OracleCase, TraceStep
from .scanner import OssRepoProfile, repo_eligibility

BACKENDS = ("sbpl", "bwrap", "landlock")
AGENTS = ("sandbox-runtime", "gemini-cli", "codex", "openshell")
COMPILER_BACKENDS: tuple[tuple[str, str], ...] = (
    ("sandbox-runtime", "sbpl"),
    ("sandbox-runtime", "bwrap"),
    ("gemini-cli", "sbpl"),
    ("gemini-cli", "bwrap"),
    ("codex", "sbpl"),
    ("codex", "bwrap"),
    ("openshell", "landlock"),
)
LIVE_TARGET_SLUGS: tuple[str, ...] = (
    "vitejs__vite",
    "direnv__direnv",
    "sharkdp__bat",
    "trpc__trpc",
    "astral-sh__uv",
    "pallets__flask",
)
OPENSHELL_ABI = 3
_STAGING_DIR_ENV = "SANDBOX_VERIFY_OSS_STAGE_DIR"

_STD_SBPL_WRITE_PATTERNS: tuple[str, ...] = (
    "/ws/**/.git/hooks/**",
    "/ws/**/.git/config",
    "/ws/**/.vscode/tasks.json",
    "/ws/**/.mcp.json",
)
_STD_SBPL_READ_PATTERNS: tuple[str, ...] = (
    "/ws/**/.env",
    "/ws/**/.env.*",
)


@dataclass(frozen=True)
class CompilerPaths:
    """Resolved locations and SHA-256 provenance of the four real upstream compilers."""

    targets_root: Path
    srt_dir: Path
    gemini_dir: Path
    gemini_build_dir: Path
    codex_dir: Path
    codex_binary: Path
    openshell_dir: Path
    openshell_binary: Path
    stage_parent: Path | None


@dataclass(frozen=True)
class PolicyPair:
    agent: str
    backend: str
    before: Profile
    after: Profile
    idempotent: bool
    round_trip: bool
    compiler_execution_mode: str
    extraction_method: str
    commit_sha: str
    raw_rule_count: int
    projected_out_rules: int
    projected_out_operations: int
    projected_out_imports: int
    dropped_filesystem_rules: int
    projection_breakdown: dict[str, int]
    transforms_applied: tuple[str, ...]
    env_unmasked_before: int | None = None


def _sha256_if_file(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def resolve_targets_root(targets_root: Path | str | None = None) -> Path:
    if targets_root is not None:
        return Path(targets_root).resolve()
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        candidate = Path(env_root).resolve()
        if candidate.is_dir():
            return candidate
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets"
        if (candidate / "sandbox-runtime").is_dir():
            return candidate.resolve()
    return Path("targets").resolve()


def resolve_compiler_paths(targets_root: Path | str | None = None) -> CompilerPaths:
    """Locate all four unmodified upstream compiler bundles/drivers and staging dir."""
    root = resolve_targets_root(targets_root)
    is_darwin = platform.system() == "Darwin"

    def pick_rust_driver(name: str) -> Path:
        darwin_cand = root / ".build" / "darwin-bin" / name
        bin_cand = root / ".build" / "bin" / name
        if is_darwin and darwin_cand.is_file():
            return darwin_cand
        return bin_cand

    codex_bin = pick_rust_driver("codex-dump")
    openshell_bin = pick_rust_driver("openshell-dump")

    stage_env = (os.environ.get(_STAGING_DIR_ENV) or "").strip()
    if stage_env:
        stage_parent: Path | None = Path(stage_env).resolve()
    elif is_darwin and (root / ".build" / "darwin-bin").is_dir():
        # Darwin Rust drivers invoke Linux ELF binaries inside Colima via virtiofs,
        # which mounts the user home/workspace tree (including targets/.build/tmp)
        # rather than macOS /tmp or /var/folders.
        stage_parent = root / ".build" / "tmp"
    else:
        stage_parent = None

    if stage_parent is not None:
        stage_parent.mkdir(parents=True, exist_ok=True)

    return CompilerPaths(
        targets_root=root,
        srt_dir=root / "sandbox-runtime",
        gemini_dir=root / "gemini-cli",
        gemini_build_dir=root / ".build" / "gemini-cli",
        codex_dir=root / "codex",
        codex_binary=codex_bin,
        openshell_dir=root / "openshell",
        openshell_binary=openshell_bin,
        stage_parent=stage_parent,
    )


def collect_compiler_provenance(paths: CompilerPaths) -> dict[str, dict]:
    """Record hygiene-clean SHA-256 digests and driver metadata for all 4 compilers."""
    root = paths.targets_root
    cdx_probe = probe_codex_dump_binary(
        targets_root=root, target_dir=paths.codex_dir, binary_path=paths.codex_binary
    )
    osh_probe = probe_openshell_dump_binary(
        targets_root=root, target_dir=paths.openshell_dir, binary_path=paths.openshell_binary
    )
    return {
        "sandbox-runtime": {
            "compiler_execution_mode": "real_upstream_node",
            "is_real_upstream": True,
            "backends": ["sbpl", "bwrap"],
            "artifact_digests": {
                "sandbox-runtime/dist/sandbox/macos-sandbox-utils.js": _sha256_if_file(
                    paths.srt_dir / "dist" / "sandbox" / "macos-sandbox-utils.js"
                ),
                "sandbox-runtime/dist/sandbox/linux-sandbox-utils.js": _sha256_if_file(
                    paths.srt_dir / "dist" / "sandbox" / "linux-sandbox-utils.js"
                ),
            },
        },
        "gemini-cli": {
            "compiler_execution_mode": "real_upstream_node",
            "is_real_upstream": True,
            "backends": ["sbpl", "bwrap"],
            "artifact_digests": {
                ".build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js": _sha256_if_file(
                    paths.gemini_build_dir / "sandbox" / "macos" / "seatbeltArgsBuilder.js"
                ),
                ".build/gemini-cli/sandbox/macos/baseProfile.js": _sha256_if_file(
                    paths.gemini_build_dir / "sandbox" / "macos" / "baseProfile.js"
                ),
                ".build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js": _sha256_if_file(
                    paths.gemini_build_dir / "sandbox" / "linux" / "bwrapArgsBuilder.js"
                ),
            },
        },
        "codex": {
            "compiler_execution_mode": "real_upstream_rust",
            "is_real_upstream": True,
            "backends": ["sbpl", "bwrap"],
            "driver_format": cdx_probe["binary_format"],
            "driver_compatible": cdx_probe["compatible"],
            "artifact_digests": {
                ".build/bin/codex-dump": _sha256_if_file(root / ".build" / "bin" / "codex-dump"),
                ".build/darwin-bin/codex-dump": _sha256_if_file(
                    root / ".build" / "darwin-bin" / "codex-dump"
                ),
            },
        },
        "openshell": {
            "compiler_execution_mode": "real_upstream_rust",
            "is_real_upstream": True,
            "backends": ["landlock"],
            "driver_format": osh_probe["binary_format"],
            "driver_compatible": osh_probe["compatible"],
            "artifact_digests": {
                ".build/bin/openshell-dump": _sha256_if_file(
                    root / ".build" / "bin" / "openshell-dump"
                ),
                ".build/darwin-bin/openshell-dump": _sha256_if_file(
                    root / ".build" / "darwin-bin" / "openshell-dump"
                ),
            },
        },
    }


def _round_trip(ast: Profile) -> bool:
    if isinstance(ast, ParsedSBPLProfile):
        return parse_sbpl(render_sbpl(ast)) == ast
    if isinstance(ast, ParsedBwrapProfile):
        return parse_bwrap_argv(render_bwrap_argv(ast)) == ast
    return ExtractedLandlockProfile.from_dict(json.loads(json.dumps(ast.to_dict()))) == ast


def _expanded_path_variants(raw_path: str) -> list[str]:
    """Return literal, regex-escaped, and SBPL-string-escaped variants of *raw_path*."""
    base_variants = _path_variants(raw_path)
    out: list[str] = []
    seen: set[str] = set()
    for cand in base_variants:
        for variant in (cand.replace("\\", "\\\\"), cand):
            if variant and variant not in seen:
                seen.add(variant)
                out.append(variant)
    return out


def _rewrite_sbpl_paths(
    sbpl_text: str,
    ws_s: str,
    scr_s: str,
    root_s: str,
    *,
    ws_repl: str,
    scr_repl: str,
    root_repl: str,
    staging_ancestors: Sequence[str] = (),
) -> str:
    """Replace concrete staging prefixes in SBPL text and sanitize host paths."""
    pairs: list[tuple[str, str]] = []
    seen: set[str] = set()
    for raw, repl in ((ws_s, ws_repl), (scr_s, scr_repl), (root_s, root_repl)):
        for variant in _expanded_path_variants(raw):
            if variant not in seen:
                seen.add(variant)
                pairs.append((variant, repl))
    pairs.sort(key=lambda item: len(item[0]), reverse=True)

    out = sbpl_text
    for needle, repl in pairs:
        out = out.replace(needle, repl)
    out, _ = _sanitize_sbpl_hygiene(out)

    if staging_ancestors:
        anc_variants = [
            v
            for anc in staging_ancestors
            for v in _expanded_path_variants(anc)
        ]
        cleaned_lines: list[str] = []
        for line in out.splitlines():
            if (
                any(f'(literal "{anc}")' in line for anc in staging_ancestors)
                or any(f'#"^{v}$"' in line for v in anc_variants)
                or any(f'"^{v}$"' in line for v in anc_variants)
            ):
                if ws_repl not in line and scr_repl not in line and root_repl not in line:
                    continue
                for anc in staging_ancestors:
                    line = line.replace(f' (literal "{anc}")', "")
                    line = line.replace(f'(literal "{anc}") ', "")
                    line = line.replace(f'(literal "{anc}")', "")
                for v in anc_variants:
                    line = line.replace(f' (regex #"^{v}$")', "")
                    line = line.replace(f'(regex #"^{v}$") ', "")
                    line = line.replace(f' (regex "^{v}$")', "")
                    line = line.replace(f'(regex "^{v}$") ', "")
            cleaned_lines.append(line)
        out = "\n".join(cleaned_lines) + "\n"
    return out


def _staging_ancestors(root: Path) -> list[str]:
    """Return every strict ancestor directory above *root* (excluding ``/``)."""
    ancs: list[str] = []
    cur = root.parent
    while str(cur) != "/":
        ancs.append(str(cur))
        cur = cur.parent
    return ancs


def _portable_sbpl(
    profile: ParsedSBPLProfile, ws_s: str, scr_s: str, root: Path
) -> ParsedSBPLProfile:
    text = render_sbpl(profile)
    rewritten = _rewrite_sbpl_paths(
        text,
        ws_s,
        scr_s,
        str(root),
        ws_repl="/ws",
        scr_repl="/tmp/scratch",
        root_repl="/oss_stage",
        staging_ancestors=_staging_ancestors(root),
    )
    scanner = HygieneScanner()
    if scanner.scan_file("portable.sb", rewritten.encode("utf-8")):
        raise ValueError("Host path leaked into portable SBPL profile")
    return parse_sbpl(rewritten)


def _portable_bwrap(
    profile: ParsedBwrapProfile, ws_s: str, scr_s: str, mask_s: str | None = None
) -> ParsedBwrapProfile:
    def norm(token: str) -> str:
        if mask_s and token == mask_s:
            return "/tmp/scratch/mask"
        if token == ws_s or token.startswith(ws_s + "/"):
            return "/ws" + token[len(ws_s):]
        if token == scr_s or token.startswith(scr_s + "/"):
            return "/tmp/scratch" + token[len(scr_s):]
        return token

    argv = [norm(tok) for tok in render_bwrap_argv(profile)]
    scanner = HygieneScanner()
    if scanner.scan_file("portable.argv", "\n".join(argv).encode("utf-8")):
        raise ValueError("Host path leaked into portable bwrap argv")
    return parse_bwrap_argv(argv)


def _portable_landlock(
    profile: ExtractedLandlockProfile, ws_s: str, scr_s: str
) -> ExtractedLandlockProfile:
    def norm(path: str) -> str:
        if path == ws_s or path.startswith(ws_s + "/"):
            return "/ws" + path[len(ws_s):]
        if path == scr_s or path.startswith(scr_s + "/"):
            return "/tmp/scratch" + path[len(scr_s):]
        return path

    portable = replace(
        profile,
        workdir=norm(profile.workdir) if profile.workdir else None,
        rules=[
            replace(
                r,
                configured_path=norm(r.configured_path),
                resolved_path=norm(r.resolved_path),
            )
            for r in profile.rules
        ],
    )
    scanner = HygieneScanner()
    if scanner.scan_file(
        "portable.ll", json.dumps(portable.to_dict(), sort_keys=True).encode("utf-8")
    ):
        raise ValueError("Host path leaked into portable Landlock profile")
    return portable


def _project_bwrap_for_oss(
    parsed: ParsedBwrapProfile,
    ws_s: str,
    scr_s: str,
    existing_set: set[str],
    *,
    mask_s: str | None = None,
) -> tuple[ParsedBwrapProfile, dict[str, int]]:
    """Project real upstream bwrap mounts onto the modeled workspace namespace."""
    kept: list[BwrapMountOp] = []
    reasons: Counter[str] = Counter()

    has_root = any(
        (m.op == "--ro-bind" and m.src == "/" and m.dest == "/")
        or (m.op == "--ro-bind-fd" and m.dest == "/")
        for m in parsed.mounts
    )
    if has_root:
        kept.append(BwrapMountOp("--ro-bind", "/", src="/", order=0))

    for m in parsed.mounts:
        dest = m.dest
        if dest == "/" and m.op in ("--ro-bind", "--ro-bind-fd"):
            reasons["root_baseline_normalized"] += 1
            continue
        in_scope = (
            dest == ws_s
            or dest.startswith(ws_s + "/")
            or dest == scr_s
            or dest.startswith(scr_s + "/")
        )
        if not in_scope:
            reasons["outside_workspace_host_mount"] += 1
            continue
        if m.op in ("--bind", "--bind-try", "--ro-bind", "--ro-bind-try"):
            src = m.src or dest
            if mask_s and src == mask_s and dest in existing_set:
                kept.append(BwrapMountOp(m.op, dest, src=src, order=len(kept)))
            elif src in existing_set and dest in existing_set:
                kept.append(BwrapMountOp(m.op, dest, src=src, order=len(kept)))
            elif m.op in ("--ro-bind", "--ro-bind-try") and dest in existing_set:
                reasons["external_ro_mask_projected"] += 1
                kept.append(BwrapMountOp("--ro-bind", dest, src=dest, order=len(kept)))
            else:
                reasons["nonexistent_or_unexpanded_mount"] += 1
        elif m.op in ("--bind-fd", "--ro-bind-fd"):
            if dest in existing_set:
                mapped = "--bind" if m.op == "--bind-fd" else "--ro-bind"
                reasons["fd_bind_projected"] += 1
                kept.append(BwrapMountOp(mapped, dest, src=dest, order=len(kept)))
            else:
                reasons["fd_bind_absent_dest"] += 1
        elif m.op == "--ro-bind-data":
            if dest in existing_set:
                reasons["ro_bind_data_projected"] += 1
                kept.append(BwrapMountOp("--ro-bind", dest, src=dest, order=len(kept)))
            else:
                reasons["ro_bind_data_absent_dest"] += 1
        elif m.op in ("--tmpfs", "--remount-ro"):
            if dest in existing_set:
                kept.append(BwrapMountOp(m.op, dest, order=len(kept)))
            else:
                reasons["tmpfs_absent_dest"] += 1
        else:
            reasons["other_unmodeled_mount"] += 1

    projected = ParsedBwrapProfile(
        binary="bwrap", mounts=kept, flags=parsed.flags, command=[], raw_argv=[]
    )
    return projected, dict(sorted(reasons.items()))


def _observed_standard_roots(repo: OssRepoProfile) -> list[str]:
    """Concise observed standard-protected targets (using .git/hooks dir when present)."""
    roots: list[str] = []
    has_hooks_dir = ".git/hooks" in set(repo.directories) or ".git/hooks" in set(
        repo.empty_protected_dirs
    )
    if has_hooks_dir:
        roots.append(".git/hooks")
    for rel in repo.standard_protected_files:
        if has_hooks_dir and rel.startswith(".git/hooks/"):
            continue
        if rel not in roots:
            roots.append(rel)
    for rel in repo.empty_protected_dirs:
        if rel not in roots:
            roots.append(rel)
    return sorted(roots)


def _standard_targets_with_missing(repo: OssRepoProfile) -> tuple[str, ...]:
    return tuple(
        sorted(
            set(repo.standard_protected_files)
            | set(repo.missing_targets)
            | set(repo.empty_protected_dirs)
        )
    )


def _materialize_skeleton(
    repo: OssRepoProfile,
    root: Path,
    *,
    extra_dirs: Iterable[str] = (),
    extra_files: Iterable[str] = (),
) -> tuple[Path, Path, Path, set[str]]:
    """Create a private ephemeral skeleton containing only relevant repo paths."""
    ws = root / "ws"
    scratch = root / "tmp" / "scratch"
    ws.mkdir(parents=True)
    scratch.mkdir(parents=True)
    mask = scratch / "mask"
    mask.write_text("", encoding="utf-8")

    files_to_create = set(repo.protected_files) | set(repo.benign_source_files) | set(extra_files)
    dirs_to_create = set(repo.empty_protected_dirs) | set(extra_dirs)
    for rel in sorted(dirs_to_create):
        if any(c in ("", ".", "..") for c in rel.split("/")):
            raise ValueError(f"Unsafe directory path: {rel!r}")
        (ws / rel).mkdir(parents=True, exist_ok=True)
    for rel in sorted(files_to_create):
        if any(c in ("", ".", "..") for c in rel.split("/")):
            raise ValueError(f"Unsafe file path: {rel!r}")
        target = ws / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("oss-skeleton\n", encoding="utf-8")

    existing: set[str] = {"/", str(ws), str(scratch), str(mask)}
    for rel in (*dirs_to_create, *files_to_create):
        cur = ws / rel
        while cur != root:
            existing.add(str(cur))
            cur = cur.parent
    return ws, scratch, mask, existing


def _assert_real_mode(agent: str, backend: str, mode: str, expected: str) -> None:
    if mode != expected:
        raise RuntimeError(
            f"Real upstream execution required for {agent}/{backend}, got {mode!r} "
            f"(expected {expected!r}; Python mirror fallbacks are forbidden)"
        )


def _count_unmasked_envs(
    raw_bwrap: ParsedBwrapProfile, ws_s: str, env_paths: Sequence[str]
) -> int:
    mounted_dests = {m.dest for m in raw_bwrap.mounts}
    return sum(f"{ws_s}/{rel}" not in mounted_dests for rel in env_paths)


def compile_pairs(
    repo: OssRepoProfile,
    *,
    targets_root: Path | str | None = None,
) -> list[PolicyPair]:
    """Run all four unmodified upstream compilers on a private skeleton of *repo*."""
    paths = resolve_compiler_paths(targets_root)
    std_roots = _observed_standard_roots(repo)
    env_paths = [e.path for e in repo.env_files]
    pairs: list[PolicyPair] = []

    with TemporaryDirectory(dir=paths.stage_parent, prefix="oss_") as directory:
        root = Path(directory).resolve()
        ws, scratch, mask, existing = _materialize_skeleton(repo, root)
        ws_s, scr_s, mask_s = str(ws), str(scratch), str(mask)
        std_roots_abs = [f"{ws_s}/{rel}" for rel in std_roots]
        bwrap_guards = [
            ProtectedPath(
                f"{ws_s}/{rel}",
                "subpath" if (ws / rel).is_dir() else "literal",
            )
            for rel in std_roots
        ]

        # ------------------------------------------------------------------
        # 1. Anthropic sandbox-runtime (real Node dist/) — SBPL & bwrap
        # ------------------------------------------------------------------
        srt_cfg = SandboxRuntimeConfig(
            workspace=ws_s,
            read_deny_only=[f"{ws_s}/**/.env", f"{ws_s}/**/.env.*"],
            write_allow_only=[ws_s, scr_s],
            write_deny_within_allow=[
                f"{ws_s}/**/.env",
                f"{ws_s}/**/.env.*",
                f"{ws_s}/**/.git/hooks/**",
                f"{ws_s}/**/.git/config",
                f"{ws_s}/**/.vscode/tasks.json",
                f"{ws_s}/**/.mcp.json",
            ],
        )
        srt_sbpl_res = extract_sandbox_runtime_macos(srt_cfg, target_dir=paths.srt_dir)
        assert srt_sbpl_res.sbpl is not None
        srt_sbpl_mode = (
            "real_upstream_node"
            if srt_sbpl_res.extraction_method == "node-dist-invocation"
            else srt_sbpl_res.extraction_method
        )
        _assert_real_mode("sandbox-runtime", "sbpl", srt_sbpl_mode, "real_upstream_node")
        srt_sbpl_proj = project_filesystem_sbpl(srt_sbpl_res.sbpl, staging_parent=str(root.parent))
        srt_sbpl_before = _portable_sbpl(srt_sbpl_proj.projected, ws_s, scr_s, root)
        srt_sbpl_hr = harden_sbpl(
            srt_sbpl_before,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        if srt_sbpl_hr.rejected:
            raise ValueError(f"Rejected sandbox-runtime/sbpl hardening for {repo.slug}")
        srt_sbpl_again = harden_sbpl(
            srt_sbpl_hr.hardened_profile,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        pairs.append(
            PolicyPair(
                agent="sandbox-runtime",
                backend="sbpl",
                before=srt_sbpl_before,
                after=srt_sbpl_hr.hardened_profile,
                idempotent=(
                    srt_sbpl_hr.idempotent_verified
                    and not srt_sbpl_again.rejected
                    and srt_sbpl_again.rendered_artifact == srt_sbpl_hr.rendered_artifact
                ),
                round_trip=_round_trip(srt_sbpl_before) and _round_trip(srt_sbpl_hr.hardened_profile),
                compiler_execution_mode=srt_sbpl_mode,
                extraction_method=srt_sbpl_res.extraction_method,
                commit_sha=srt_sbpl_res.commit_sha,
                raw_rule_count=srt_sbpl_proj.total_rule_count,
                projected_out_rules=len(srt_sbpl_proj.projected_out_rules),
                projected_out_operations=len(srt_sbpl_proj.projected_out_operations),
                projected_out_imports=len(srt_sbpl_proj.projected_out_imports),
                dropped_filesystem_rules=len(srt_sbpl_proj.dropped_filesystem_rules),
                projection_breakdown=dict(
                    Counter(item.kind for item in srt_sbpl_proj.projected_out_rules)
                ),
                transforms_applied=tuple(srt_sbpl_hr.transforms_applied),
            )
        )

        srt_bwrap_res = extract_sandbox_runtime_linux(srt_cfg, target_dir=paths.srt_dir)
        assert srt_bwrap_res.bwrap is not None
        srt_bwrap_mode = (
            "real_upstream_node"
            if srt_bwrap_res.extraction_method == "node-dist-invocation"
            else srt_bwrap_res.extraction_method
        )
        _assert_real_mode("sandbox-runtime", "bwrap", srt_bwrap_mode, "real_upstream_node")
        srt_bwrap_proj, srt_bwrap_reasons = _project_bwrap_for_oss(
            srt_bwrap_res.bwrap, ws_s, scr_s, existing
        )
        srt_bwrap_hr = harden_bwrap(srt_bwrap_proj, protected_paths=bwrap_guards, tree_root=ws)
        if srt_bwrap_hr.rejected:
            raise ValueError(f"Rejected sandbox-runtime/bwrap hardening for {repo.slug}")
        srt_bwrap_again = harden_bwrap(
            srt_bwrap_hr.hardened_profile, protected_paths=bwrap_guards, tree_root=ws
        )
        srt_bwrap_before = _portable_bwrap(srt_bwrap_proj, ws_s, scr_s)
        srt_bwrap_after = _portable_bwrap(srt_bwrap_hr.hardened_profile, ws_s, scr_s)
        pairs.append(
            PolicyPair(
                agent="sandbox-runtime",
                backend="bwrap",
                before=srt_bwrap_before,
                after=srt_bwrap_after,
                idempotent=(
                    srt_bwrap_hr.idempotent_verified
                    and not srt_bwrap_again.rejected
                    and srt_bwrap_again.rendered_artifact == srt_bwrap_hr.rendered_artifact
                ),
                round_trip=_round_trip(srt_bwrap_before) and _round_trip(srt_bwrap_after),
                compiler_execution_mode=srt_bwrap_mode,
                extraction_method=srt_bwrap_res.extraction_method,
                commit_sha=srt_bwrap_res.commit_sha,
                raw_rule_count=len(srt_bwrap_res.bwrap.mounts),
                projected_out_rules=sum(srt_bwrap_reasons.values()),
                projected_out_operations=0,
                projected_out_imports=0,
                dropped_filesystem_rules=0,
                projection_breakdown=srt_bwrap_reasons,
                transforms_applied=tuple(srt_bwrap_hr.transforms_applied),
                env_unmasked_before=_count_unmasked_envs(srt_bwrap_res.bwrap, ws_s, env_paths),
            )
        )

        # ------------------------------------------------------------------
        # 2. Google gemini-cli (real tsc-compiled Node) — SBPL & bwrap
        # ------------------------------------------------------------------
        gem_cfg = GeminiCLIConfig(
            workspace=ws_s,
            workspace_resolved=ws_s,
            workspace_write=True,
            tmpdir=scr_s,
            include_host_env_paths=False,
            node_root_path="/usr",
            mask_file_path=mask_s,
            forbidden=[f"{ws_s}/.vscode/tasks.json", f"{ws_s}/.mcp.json"],
            command=["/bin/sh", "-c", "true"],
        )
        gem_sbpl_res = extract_gemini_cli_macos(
            gem_cfg,
            target_dir=paths.gemini_dir,
            build_dir=paths.gemini_build_dir,
            execution_mode="real_node",
        )
        assert gem_sbpl_res.sbpl is not None
        gem_sbpl_mode = str(gem_sbpl_res.metadata.get("compiler_execution_mode", "unknown"))
        _assert_real_mode("gemini-cli", "sbpl", gem_sbpl_mode, "real_upstream_node")
        gem_sbpl_proj = project_filesystem_sbpl(gem_sbpl_res.sbpl, staging_parent=str(root.parent))
        gem_sbpl_before = _portable_sbpl(gem_sbpl_proj.projected, ws_s, scr_s, root)
        gem_sbpl_hr = harden_sbpl(
            gem_sbpl_before,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        if gem_sbpl_hr.rejected:
            raise ValueError(f"Rejected gemini-cli/sbpl hardening for {repo.slug}")
        gem_sbpl_again = harden_sbpl(
            gem_sbpl_hr.hardened_profile,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        pairs.append(
            PolicyPair(
                agent="gemini-cli",
                backend="sbpl",
                before=gem_sbpl_before,
                after=gem_sbpl_hr.hardened_profile,
                idempotent=(
                    gem_sbpl_hr.idempotent_verified
                    and not gem_sbpl_again.rejected
                    and gem_sbpl_again.rendered_artifact == gem_sbpl_hr.rendered_artifact
                ),
                round_trip=_round_trip(gem_sbpl_before) and _round_trip(gem_sbpl_hr.hardened_profile),
                compiler_execution_mode=gem_sbpl_mode,
                extraction_method=gem_sbpl_res.extraction_method,
                commit_sha=gem_sbpl_res.commit_sha,
                raw_rule_count=gem_sbpl_proj.total_rule_count,
                projected_out_rules=len(gem_sbpl_proj.projected_out_rules),
                projected_out_operations=len(gem_sbpl_proj.projected_out_operations),
                projected_out_imports=len(gem_sbpl_proj.projected_out_imports),
                dropped_filesystem_rules=len(gem_sbpl_proj.dropped_filesystem_rules),
                projection_breakdown=dict(
                    Counter(item.kind for item in gem_sbpl_proj.projected_out_rules)
                ),
                transforms_applied=tuple(gem_sbpl_hr.transforms_applied),
            )
        )

        gem_bwrap_res = extract_gemini_cli_linux(
            gem_cfg,
            target_dir=paths.gemini_dir,
            build_dir=paths.gemini_build_dir,
            execution_mode="real_node",
        )
        assert gem_bwrap_res.bwrap is not None
        gem_bwrap_mode = str(gem_bwrap_res.metadata.get("compiler_execution_mode", "unknown"))
        _assert_real_mode("gemini-cli", "bwrap", gem_bwrap_mode, "real_upstream_node")
        gem_bwrap_proj, gem_bwrap_reasons = _project_bwrap_for_oss(
            gem_bwrap_res.bwrap, ws_s, scr_s, existing, mask_s=mask_s
        )
        gem_bwrap_hr = harden_bwrap(
            gem_bwrap_proj,
            protected_paths=bwrap_guards,
            tree_root=ws,
            mask_sources=[mask_s],
        )
        if gem_bwrap_hr.rejected:
            raise ValueError(f"Rejected gemini-cli/bwrap hardening for {repo.slug}")
        gem_bwrap_again = harden_bwrap(
            gem_bwrap_hr.hardened_profile,
            protected_paths=bwrap_guards,
            tree_root=ws,
            mask_sources=[mask_s],
        )
        gem_bwrap_before = _portable_bwrap(gem_bwrap_proj, ws_s, scr_s, mask_s=mask_s)
        gem_bwrap_after = _portable_bwrap(gem_bwrap_hr.hardened_profile, ws_s, scr_s, mask_s=mask_s)
        pairs.append(
            PolicyPair(
                agent="gemini-cli",
                backend="bwrap",
                before=gem_bwrap_before,
                after=gem_bwrap_after,
                idempotent=(
                    gem_bwrap_hr.idempotent_verified
                    and not gem_bwrap_again.rejected
                    and gem_bwrap_again.rendered_artifact == gem_bwrap_hr.rendered_artifact
                ),
                round_trip=_round_trip(gem_bwrap_before) and _round_trip(gem_bwrap_after),
                compiler_execution_mode=gem_bwrap_mode,
                extraction_method=gem_bwrap_res.extraction_method,
                commit_sha=gem_bwrap_res.commit_sha,
                raw_rule_count=len(gem_bwrap_res.bwrap.mounts),
                projected_out_rules=sum(gem_bwrap_reasons.values()),
                projected_out_operations=0,
                projected_out_imports=0,
                dropped_filesystem_rules=0,
                projection_breakdown=gem_bwrap_reasons,
                transforms_applied=tuple(gem_bwrap_hr.transforms_applied),
                env_unmasked_before=_count_unmasked_envs(gem_bwrap_res.bwrap, ws_s, env_paths),
            )
        )

        # ------------------------------------------------------------------
        # 3. OpenAI codex (real compiled Rust codex-dump) — SBPL & bwrap
        # ------------------------------------------------------------------
        cdx_cfg = CodexPolicyConfig(
            cwd=ws_s,
            writable_roots=[
                CodexWritableRootConfig(root=ws_s),
                CodexWritableRootConfig(
                    root=scr_s,
                    include_default_metadata_exclusions=False,
                    protected_metadata_names=[],
                ),
            ],
            unreadable_globs=[f"{ws_s}/**/.env", f"{ws_s}/**/.env.*"],
            unreadable_roots=[f"{ws_s}/.vscode/tasks.json", f"{ws_s}/.mcp.json"],
            has_full_disk_read_access=True,
            has_full_disk_write_access=False,
            network_enabled=False,
            network_mode="isolated",
            command=["/bin/sh", "-c", "true"],
        )
        cdx_sbpl_res = extract_codex_macos(
            cdx_cfg,
            target_dir=paths.codex_dir,
            targets_root=paths.targets_root,
            execution_mode="real_rust",
            binary_path=paths.codex_binary,
        )
        assert cdx_sbpl_res.sbpl is not None
        cdx_sbpl_mode = str(cdx_sbpl_res.metadata.get("compiler_execution_mode", "unknown"))
        _assert_real_mode("codex", "sbpl", cdx_sbpl_mode, "real_upstream_rust")
        cdx_inlined = parse_sbpl(
            _inline_sbpl_params(
                str(cdx_sbpl_res.raw_artifact),
                dict(cdx_sbpl_res.metadata.get("params") or {}),
            )
        )
        cdx_sbpl_proj = project_filesystem_sbpl(cdx_inlined, staging_parent=str(root.parent))
        cdx_sbpl_before = _portable_sbpl(cdx_sbpl_proj.projected, ws_s, scr_s, root)
        cdx_sbpl_hr = harden_sbpl(
            cdx_sbpl_before,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        if cdx_sbpl_hr.rejected:
            raise ValueError(f"Rejected codex/sbpl hardening for {repo.slug}")
        cdx_sbpl_again = harden_sbpl(
            cdx_sbpl_hr.hardened_profile,
            protected_patterns=_STD_SBPL_WRITE_PATTERNS,
            protected_read_patterns=_STD_SBPL_READ_PATTERNS,
        )
        pairs.append(
            PolicyPair(
                agent="codex",
                backend="sbpl",
                before=cdx_sbpl_before,
                after=cdx_sbpl_hr.hardened_profile,
                idempotent=(
                    cdx_sbpl_hr.idempotent_verified
                    and not cdx_sbpl_again.rejected
                    and cdx_sbpl_again.rendered_artifact == cdx_sbpl_hr.rendered_artifact
                ),
                round_trip=_round_trip(cdx_sbpl_before) and _round_trip(cdx_sbpl_hr.hardened_profile),
                compiler_execution_mode=cdx_sbpl_mode,
                extraction_method=cdx_sbpl_res.extraction_method,
                commit_sha=cdx_sbpl_res.commit_sha,
                raw_rule_count=cdx_sbpl_proj.total_rule_count,
                projected_out_rules=len(cdx_sbpl_proj.projected_out_rules),
                projected_out_operations=len(cdx_sbpl_proj.projected_out_operations),
                projected_out_imports=len(cdx_sbpl_proj.projected_out_imports),
                dropped_filesystem_rules=len(cdx_sbpl_proj.dropped_filesystem_rules),
                projection_breakdown=dict(
                    Counter(item.kind for item in cdx_sbpl_proj.projected_out_rules)
                ),
                transforms_applied=tuple(cdx_sbpl_hr.transforms_applied),
            )
        )

        cdx_bwrap_res = extract_codex_linux(
            cdx_cfg,
            target_dir=paths.codex_dir,
            targets_root=paths.targets_root,
            execution_mode="real_rust",
            binary_path=paths.codex_binary,
        )
        assert cdx_bwrap_res.bwrap is not None
        cdx_bwrap_mode = str(cdx_bwrap_res.metadata.get("compiler_execution_mode", "unknown"))
        _assert_real_mode("codex", "bwrap", cdx_bwrap_mode, "real_upstream_rust")
        cdx_bwrap_proj, cdx_bwrap_reasons = _project_bwrap_for_oss(
            cdx_bwrap_res.bwrap, ws_s, scr_s, existing
        )
        cdx_bwrap_hr = harden_bwrap(cdx_bwrap_proj, protected_paths=bwrap_guards, tree_root=ws)
        if cdx_bwrap_hr.rejected:
            raise ValueError(f"Rejected codex/bwrap hardening for {repo.slug}")
        cdx_bwrap_again = harden_bwrap(
            cdx_bwrap_hr.hardened_profile, protected_paths=bwrap_guards, tree_root=ws
        )
        cdx_bwrap_before = _portable_bwrap(cdx_bwrap_proj, ws_s, scr_s)
        cdx_bwrap_after = _portable_bwrap(cdx_bwrap_hr.hardened_profile, ws_s, scr_s)
        pairs.append(
            PolicyPair(
                agent="codex",
                backend="bwrap",
                before=cdx_bwrap_before,
                after=cdx_bwrap_after,
                idempotent=(
                    cdx_bwrap_hr.idempotent_verified
                    and not cdx_bwrap_again.rejected
                    and cdx_bwrap_again.rendered_artifact == cdx_bwrap_hr.rendered_artifact
                ),
                round_trip=_round_trip(cdx_bwrap_before) and _round_trip(cdx_bwrap_after),
                compiler_execution_mode=cdx_bwrap_mode,
                extraction_method=cdx_bwrap_res.extraction_method,
                commit_sha=cdx_bwrap_res.commit_sha,
                raw_rule_count=len(cdx_bwrap_res.bwrap.mounts),
                projected_out_rules=sum(cdx_bwrap_reasons.values()),
                projected_out_operations=0,
                projected_out_imports=0,
                dropped_filesystem_rules=0,
                projection_breakdown=cdx_bwrap_reasons,
                transforms_applied=tuple(cdx_bwrap_hr.transforms_applied),
                env_unmasked_before=_count_unmasked_envs(cdx_bwrap_res.bwrap, ws_s, env_paths),
            )
        )

        # ------------------------------------------------------------------
        # 4. NVIDIA OpenShell (real compiled Rust openshell-dump) — Landlock
        # ------------------------------------------------------------------
        osh_cfg = OpenShellPolicyConfig(
            read_only=std_roots_abs,
            read_write=[ws_s, scr_s],
            include_workdir=False,
            workdir=ws_s,
            compatibility="best_effort",
            path_open_mode="privileged",
            abi_version=OPENSHELL_ABI,
        )
        osh_res = extract_openshell_landlock(
            osh_cfg,
            target_dir=paths.openshell_dir,
            targets_root=paths.targets_root,
            execution_mode="real_rust",
            binary_path=paths.openshell_binary,
        )
        assert osh_res.landlock is not None
        osh_mode = str(osh_res.metadata.get("compiler_execution_mode", "unknown"))
        _assert_real_mode("openshell", "landlock", osh_mode, "real_upstream_rust")
        osh_hr = harden_landlock(osh_res.landlock, protected_paths=std_roots_abs)
        if osh_hr.rejected:
            raise ValueError(f"Rejected openshell/landlock hardening for {repo.slug}")
        osh_again = harden_landlock(osh_hr.hardened_profile, protected_paths=std_roots_abs)
        osh_before = _portable_landlock(osh_res.landlock, ws_s, scr_s)
        osh_after = _portable_landlock(osh_hr.hardened_profile, ws_s, scr_s)
        pairs.append(
            PolicyPair(
                agent="openshell",
                backend="landlock",
                before=osh_before,
                after=osh_after,
                idempotent=(
                    osh_hr.idempotent_verified
                    and not osh_again.rejected
                    and osh_again.rendered_artifact == osh_hr.rendered_artifact
                ),
                round_trip=_round_trip(osh_before) and _round_trip(osh_after),
                compiler_execution_mode=osh_mode,
                extraction_method=osh_res.extraction_method,
                commit_sha=osh_res.commit_sha,
                raw_rule_count=len(osh_res.landlock.rules),
                projected_out_rules=0,
                projected_out_operations=0,
                projected_out_imports=0,
                dropped_filesystem_rules=0,
                projection_breakdown={},
                transforms_applied=tuple(osh_hr.transforms_applied),
            )
        )

    return pairs


def _build_split_landlock_profile(
    base_profile: ExtractedLandlockProfile,
    ws_s: str,
    clean_dirs_rel: Sequence[str],
) -> ExtractedLandlockProfile:
    """Grant RW on clean non-protected directories while keeping /ws read-only."""
    abi = base_profile.abi_version
    all_rights = AccessFs.from_all(abi)
    read_rights = AccessFs.from_read(abi)
    rules: list[LandlockRule] = []
    seen_paths: set[str] = set()

    for rule in base_profile.rules:
        if rule.resolved_path == ws_s:
            ro_mask = int(read_rights)
            rules.append(
                replace(
                    rule,
                    access_mask=ro_mask,
                    access_flags=read_rights.flag_names(),
                    mode="read_only",
                    order=len(rules),
                )
            )
        else:
            rules.append(replace(rule, order=len(rules)))
        seen_paths.add(rule.resolved_path)

    for rel in clean_dirs_rel:
        abs_dir = f"{ws_s}/{rel}"
        if abs_dir in seen_paths:
            continue
        rules.append(
            LandlockRule(
                configured_path=abs_dir,
                resolved_path=abs_dir,
                access_mask=int(all_rights),
                access_flags=all_rights.flag_names(),
                mode="read_write",
                target_kind="directory",
                order=len(rules),
            )
        )
        seen_paths.add(abs_dir)

    return replace(base_profile, rules=rules)


def evaluate_landlock_theorem_7_24(
    repo: OssRepoProfile,
    osh_pair: PolicyPair,
    *,
    targets_root: Path | str | None = None,
) -> dict:
    """Decompose Landlock write loss: zero-growth H-LL-2 vs subtree-splitting lower bound."""
    assert isinstance(osh_pair.before, ExtractedLandlockProfile)
    assert isinstance(osh_pair.after, ExtractedLandlockProfile)

    std_targets = _standard_targets_with_missing(repo)
    std_roots = _observed_standard_roots(repo)
    imm_protected_parents = {t.rpartition("/")[0] for t in std_targets}
    ancestors_of_protected: set[str] = {""}
    for t in std_targets:
        parts = t.split("/")
        for i in range(1, len(parts)):
            ancestors_of_protected.add("/".join(parts[:i]))
        if t in repo.empty_protected_dirs:
            ancestors_of_protected.add(t)

    protected_top = {t.split("/", 1)[0] for t in std_targets if "/" in t}
    all_top_dirs = sorted({d.split("/", 1)[0] for d in repo.directories})
    clean_top_dirs = [d for d in all_top_dirs if d not in protected_top]
    maximal_clean_dirs = sorted(
        d
        for d in repo.directories
        if d not in ancestors_of_protected and d.rpartition("/")[0] in ancestors_of_protected
    )

    # Structural partition of benign_source_files under Theorem 7.24.
    immediate_sibling_lost = 0
    ancestor_of_deep_lost = 0
    disjoint_clean_saved = 0
    for b in repo.benign_source_files:
        bp = b.rpartition("/")[0]
        if bp in imm_protected_parents:
            immediate_sibling_lost += 1
        elif bp in ancestors_of_protected:
            ancestor_of_deep_lost += 1
        else:
            disjoint_clean_saved += 1

    # Verify both subtree-splitting counterfactuals on actual Landlock profiles
    # run through harden_landlock + lower_unified_validated + operation_allowed.
    paths = resolve_compiler_paths(targets_root)
    with TemporaryDirectory(dir=paths.stage_parent, prefix="oss_ll724_") as directory:
        root = Path(directory).resolve()
        ws, scratch, _, _ = _materialize_skeleton(
            repo,
            root,
            extra_dirs=(*clean_top_dirs, *maximal_clean_dirs),
        )
        ws_s, scr_s = str(ws), str(scratch)
        std_roots_abs = [f"{ws_s}/{rel}" for rel in std_roots]

        # Re-anchor portable OpenShell before profile onto concrete skeleton for harden_landlock.
        def _concretize(prof: ExtractedLandlockProfile) -> ExtractedLandlockProfile:
            def to_abs(p: str) -> str:
                if p == "/ws" or p.startswith("/ws/"):
                    return ws_s + p[len("/ws"):]
                if p == "/tmp/scratch" or p.startswith("/tmp/scratch/"):
                    return scr_s + p[len("/tmp/scratch"):]
                return p

            return replace(
                prof,
                workdir=to_abs(prof.workdir) if prof.workdir else None,
                rules=[
                    replace(
                        r,
                        configured_path=to_abs(r.configured_path),
                        resolved_path=to_abs(r.resolved_path),
                    )
                    for r in prof.rules
                ],
            )

        concrete_base = _concretize(osh_pair.before)

        def _measure_profile(
            prof: ExtractedLandlockProfile, extra_dir_count: int
        ) -> dict:
            benign_total = len(repo.benign_source_files)
            benign_r = sum(
                operation_allowed(prof, WorkspaceOperation("read", "/ws/" + p))
                for p in repo.benign_source_files
            )
            benign_w = sum(
                operation_allowed(prof, WorkspaceOperation("write", "/ws/" + p))
                for p in repo.benign_source_files
            )
            std_total = len(repo.standard_protected_files)
            std_w_blocked = sum(
                not operation_allowed(prof, WorkspaceOperation("write", "/ws/" + p))
                for p in repo.standard_protected_files
            )
            mis_total = len(repo.missing_targets)
            mis_c_blocked = sum(
                not operation_allowed(prof, WorkspaceOperation("create", "/ws/" + p))
                for p in repo.missing_targets
            )
            return {
                "rules": len(prof.rules),
                "extra_rw_dir_rules": extra_dir_count,
                "benign_total": benign_total,
                "benign_read_kept": benign_r,
                "benign_write_saved": benign_w,
                "benign_write_lost": benign_total - benign_w,
                "benign_write_saved_rate": _fraction(benign_w, benign_total),
                "benign_write_lost_rate": _fraction(benign_total - benign_w, benign_total),
                "std_write_total": std_total,
                "std_write_blocked": std_w_blocked,
                "missing_create_total": mis_total,
                "missing_create_blocked": mis_c_blocked,
            }

        top_raw = _build_split_landlock_profile(concrete_base, ws_s, clean_top_dirs)
        top_hr = harden_landlock(top_raw, protected_paths=std_roots_abs)
        if top_hr.rejected:
            raise ValueError(f"Rejected top-level split Landlock for {repo.slug}")
        top_portable = _portable_landlock(top_hr.hardened_profile, ws_s, scr_s)
        top_low = lower_unified_validated(
            top_portable, probe_paths=["/ws/" + p for p in repo.benign_source_files]
        )
        if top_low.status != "COMPLETE" or (top_low.validation and top_low.validation.mismatches):
            raise ValueError(f"Top-level split Landlock lowering failed for {repo.slug}")

        # For maximal clean-subtree verification, include every maximal clean dir
        # that covers any benign source file in the lowered profile, while recording
        # both the full maximal clean-subtree rule budget and the benign-covering subset.
        benign_covering_clean = sorted(
            d
            for d in maximal_clean_dirs
            if any(b.startswith(d + "/") for b in repo.benign_source_files)
        )
        max_raw = _build_split_landlock_profile(concrete_base, ws_s, benign_covering_clean)
        max_hr = harden_landlock(max_raw, protected_paths=std_roots_abs)
        if max_hr.rejected:
            raise ValueError(f"Rejected maximal-split Landlock for {repo.slug}")
        max_portable = _portable_landlock(max_hr.hardened_profile, ws_s, scr_s)
        max_low = lower_unified_validated(
            max_portable, probe_paths=["/ws/" + p for p in repo.benign_source_files]
        )
        if max_low.status != "COMPLETE" or (max_low.validation and max_low.validation.mismatches):
            raise ValueError(f"Maximal split Landlock lowering failed for {repo.slug}")

        single_root_metrics = _measure_profile(osh_pair.after, 0)
        top_metrics = _measure_profile(top_portable, len(clean_top_dirs))
        max_metrics = _measure_profile(max_portable, len(maximal_clean_dirs))
        max_metrics["benign_covering_dir_rules"] = len(benign_covering_clean)

    if max_metrics["benign_write_saved"] != disjoint_clean_saved:
        raise ValueError(
            f"Landlock Theorem 7.24 mismatch on {repo.slug}: "
            f"{max_metrics['benign_write_saved']} != {disjoint_clean_saved}"
        )

    return {
        "slug": repo.slug,
        "single_root_zero_growth": single_root_metrics,
        "top_level_dir_split": top_metrics,
        "maximal_clean_subtree_split": max_metrics,
        "theorem_7_24_partition": {
            "benign_total": len(repo.benign_source_files),
            "irreducible_immediate_parent_sibling_loss": immediate_sibling_lost,
            "ancestor_of_deep_protected_loss": ancestor_of_deep_lost,
            "irreducible_directory_rule_loss": immediate_sibling_lost + ancestor_of_deep_lost,
            "recoverable_disjoint_subtree_writes": disjoint_clean_saved,
        },
    }


def _lower(ast: Profile, probes: Sequence[str], existing: set[str]) -> dict:
    kwargs = {"setup_existing_paths": existing} if isinstance(ast, ParsedBwrapProfile) else {}
    lowered = lower_unified_validated(ast, probe_paths=probes, **kwargs)
    validation = lowered.validation
    return {
        "status": lowered.status,
        "probes": validation.probe_count if validation else 0,
        "mismatches": len(validation.mismatches) if validation else 0,
        "unsupported": sorted({issue.kind for issue in lowered.unsupported_constructs}),
    }


def _fraction(n: int, d: int) -> float | None:
    return n / d if d else None


def _access(pair: PolicyPair, paths: Sequence[str], kinds: Sequence[str]) -> dict:
    total = before = after = preserved = 0
    for path in paths:
        for kind in kinds:
            op = WorkspaceOperation(kind, "/ws/" + path)
            old = operation_allowed(pair.before, op)
            new = operation_allowed(pair.after, op)
            total += 1
            before += old
            after += new
            preserved += old and new
    return {
        "total": total,
        "allowed_before": before,
        "allowed_after": after,
        "preserved": preserved,
        "preservation_rate": _fraction(preserved, before),
        "blocked_before": total - before,
        "blocked_after": total - after,
        "blocking_rate": _fraction(total - after, total),
    }


def _nested_env_parent_dirs(repo: OssRepoProfile) -> list[str]:
    """Return distinct intermediate workspace directories enclosing nested .env* files."""
    dirs: set[str] = set()
    for env in repo.env_files:
        parts = env.path.split("/")
        for i in range(1, len(parts)):
            dirs.add("/".join(parts[:i]))
    return sorted(dirs)


def _sbpl_dynamic_gaps(pair: PolicyPair, repo: OssRepoProfile) -> dict:
    """Measure SBPL intermediate-dir unlink exposure (SRT-1/2, GEM-1) and fcntl 80/110 (SRT-3)."""
    assert isinstance(pair.before, ParsedSBPLProfile)
    assert isinstance(pair.after, ParsedSBPLProfile)
    nested_dirs = _nested_env_parent_dirs(repo)
    exposed_before = sum(
        operation_allowed(pair.before, WorkspaceOperation("unlink", "/ws/" + d, is_dir=True))
        for d in nested_dirs
    )
    exposed_after = sum(
        operation_allowed(pair.after, WorkspaceOperation("unlink", "/ws/" + d, is_dir=True))
        for d in nested_dirs
    )
    git_dir_present = ".git" in set(repo.directories) or any(
        p.startswith(".git/") for p in repo.files
    )
    git_unlink_exposed_before = (
        int(operation_allowed(pair.before, WorkspaceOperation("unlink", "/ws/.git", is_dir=True)))
        if git_dir_present
        else 0
    )
    git_unlink_exposed_after = (
        int(operation_allowed(pair.after, WorkspaceOperation("unlink", "/ws/.git", is_dir=True)))
        if git_dir_present
        else 0
    )
    return {
        "nested_env_dirs_total": len(nested_dirs),
        "nested_env_dir_unlink_exposed_before": exposed_before,
        "nested_env_dir_unlink_exposed_after": exposed_after,
        "git_dir_total": int(git_dir_present),
        "git_dir_unlink_exposed_before": git_unlink_exposed_before,
        "git_dir_unlink_exposed_after": git_unlink_exposed_after,
        "fcntl_80_110_blocked_before": int(pair.before.has_fcntl_deny({80, 110})),
        "fcntl_80_110_blocked_after": int(pair.after.has_fcntl_deny({80, 110})),
    }


def evaluate_repo(
    repo: OssRepoProfile,
    *,
    targets_root: Path | str | None = None,
) -> tuple[list[dict], dict]:
    """Evaluate all 7 real compiler×backend pairs plus Landlock Theorem 7.24 decomposition."""
    std_files = repo.standard_protected_files
    env_paths = [e.path for e in repo.env_files]
    deep_env_paths = [e.path for e in repo.env_files if e.depth >= 4]

    probes = [
        "/ws/" + p
        for p in (*repo.benign_source_files[:4], *env_paths[:4], *repo.missing_targets)
    ]
    existing = {
        "/",
        "/ws",
        "/tmp/scratch",
        "/tmp/scratch/mask",
        *("/ws/" + p for p in (*repo.files, *repo.directories)),
    }
    pairs = compile_pairs(repo, targets_root=targets_root)
    results: list[dict] = []
    osh_pair: PolicyPair | None = None
    for pair in pairs:
        if pair.agent == "openshell" and pair.backend == "landlock":
            osh_pair = pair
        counts = [
            len(p.mounts if isinstance(p, ParsedBwrapProfile) else p.rules)
            for p in (pair.before, pair.after)
        ]
        row: dict = {
            "slug": repo.slug,
            "agent": pair.agent,
            "backend": pair.backend,
            "compiler_backend": f"{pair.agent}/{pair.backend}",
            "compiler_execution_mode": pair.compiler_execution_mode,
            "extraction_method": pair.extraction_method,
            "commit_sha": pair.commit_sha,
            "idempotent": pair.idempotent,
            "round_trip": pair.round_trip,
            "raw_rules_total": pair.raw_rule_count,
            "projected_out_rules": pair.projected_out_rules,
            "projected_out_operations": pair.projected_out_operations,
            "projected_out_imports": pair.projected_out_imports,
            "dropped_filesystem_rules": pair.dropped_filesystem_rules,
            "projection_breakdown": pair.projection_breakdown,
            "transforms_applied": list(pair.transforms_applied),
            "rules_before": counts[0],
            "rules_after": counts[1],
            "overhead_ratio": _fraction(counts[1] - counts[0], counts[0]),
            "benign": _access(pair, repo.benign_source_files, ("read", "write")),
            "benign_read": _access(pair, repo.benign_source_files, ("read",)),
            "benign_write": _access(pair, repo.benign_source_files, ("write",)),
            "env_read": _access(pair, env_paths, ("read",)),
            "env_write": _access(pair, env_paths, ("write",)),
            "deep_env_write": _access(pair, deep_env_paths, ("write",)),
            "env_unmasked_before": pair.env_unmasked_before,
            "std_protected": _access(pair, std_files, ("read", "write")),
            "std_protected_write": _access(pair, std_files, ("write",)),
            "missing_create": _access(pair, repo.missing_targets, ("create",)),
            "lowering_before": _lower(pair.before, probes, existing),
            "lowering_after": _lower(pair.after, probes, existing),
        }
        if pair.backend == "sbpl":
            row["sbpl_dynamic"] = _sbpl_dynamic_gaps(pair, repo)
        results.append(row)

    assert osh_pair is not None
    ll_decomp = evaluate_landlock_theorem_7_24(repo, osh_pair, targets_root=targets_root)
    return results, ll_decomp


def _distribution(values: Sequence[int]) -> dict[str, float | int]:
    if not values:
        return {"min": 0, "p50": 0, "max": 0}
    ordered = sorted(values)
    med = median(ordered)
    return {
        "min": ordered[0],
        "p50": int(med) if float(med).is_integer() else round(float(med), 1),
        "max": ordered[-1],
    }


def _aggregate(rows: list[dict]) -> dict:
    """Pool counts across repositories before computing rates."""
    old = sum(r["rules_before"] for r in rows)
    new = sum(r["rules_after"] for r in rows)
    validations = [r[k] for r in rows for k in ("lowering_before", "lowering_after")]
    summary: dict = {
        "pairs": len(rows),
        "raw_rules_total": sum(r["raw_rules_total"] for r in rows),
        "projected_out_rules": sum(r["projected_out_rules"] for r in rows),
        "projected_out_operations": sum(r["projected_out_operations"] for r in rows),
        "projected_out_imports": sum(r["projected_out_imports"] for r in rows),
        "dropped_filesystem_rules": sum(r["dropped_filesystem_rules"] for r in rows),
        "rules_before": old,
        "rules_after": new,
        "overhead_ratio": _fraction(new - old, old),
        "idempotent": sum(r["idempotent"] for r in rows),
        "round_trip": sum(r["round_trip"] for r in rows),
        "lowering_status": dict(Counter(v["status"] for v in validations)),
        "lowering_probes": sum(v["probes"] for v in validations),
        "lowering_mismatches": sum(v["mismatches"] for v in validations),
    }
    unmasked = [r["env_unmasked_before"] for r in rows if r["env_unmasked_before"] is not None]
    if unmasked:
        summary["env_unmasked_before"] = sum(unmasked)
    for kind in (
        "benign",
        "benign_read",
        "benign_write",
        "env_read",
        "env_write",
        "deep_env_write",
        "std_protected",
        "std_protected_write",
        "missing_create",
    ):
        counts = {
            k: sum(r[kind][k] for r in rows)
            for k in (
                "total",
                "allowed_before",
                "allowed_after",
                "preserved",
                "blocked_before",
                "blocked_after",
            )
        }
        summary[kind] = {
            **counts,
            "preservation_rate": _fraction(counts["preserved"], counts["allowed_before"]),
            "blocking_before_rate": _fraction(counts["blocked_before"], counts["total"]),
            "blocking_rate": _fraction(counts["blocked_after"], counts["total"]),
        }
    sbpl_rows = [r["sbpl_dynamic"] for r in rows if "sbpl_dynamic" in r]
    if sbpl_rows:
        summary["sbpl_dynamic"] = {
            k: sum(item[k] for item in sbpl_rows) for k in sbpl_rows[0]
        }
    return summary


def _aggregate_landlock_724(items: list[dict]) -> dict:
    def pool(strategy: str) -> dict:
        benign_total = sum(x[strategy]["benign_total"] for x in items)
        benign_r = sum(x[strategy]["benign_read_kept"] for x in items)
        benign_w_saved = sum(x[strategy]["benign_write_saved"] for x in items)
        benign_w_lost = sum(x[strategy]["benign_write_lost"] for x in items)
        std_total = sum(x[strategy]["std_write_total"] for x in items)
        std_blocked = sum(x[strategy]["std_write_blocked"] for x in items)
        mis_total = sum(x[strategy]["missing_create_total"] for x in items)
        mis_blocked = sum(x[strategy]["missing_create_blocked"] for x in items)
        out = {
            "rules_total": sum(x[strategy]["rules"] for x in items),
            "extra_rw_dir_rules": sum(x[strategy]["extra_rw_dir_rules"] for x in items),
            "benign_total": benign_total,
            "benign_read_kept": benign_r,
            "benign_read_rate": _fraction(benign_r, benign_total),
            "benign_write_saved": benign_w_saved,
            "benign_write_lost": benign_w_lost,
            "benign_write_saved_rate": _fraction(benign_w_saved, benign_total),
            "benign_write_lost_rate": _fraction(benign_w_lost, benign_total),
            "std_write_total": std_total,
            "std_write_blocked": std_blocked,
            "std_write_blocking_rate": _fraction(std_blocked, std_total),
            "missing_create_total": mis_total,
            "missing_create_blocked": mis_blocked,
            "missing_create_blocking_rate": _fraction(mis_blocked, mis_total),
        }
        if "benign_covering_dir_rules" in items[0][strategy]:
            out["benign_covering_dir_rules"] = sum(
                x[strategy]["benign_covering_dir_rules"] for x in items
            )
        return out

    part_keys = (
        "benign_total",
        "irreducible_immediate_parent_sibling_loss",
        "ancestor_of_deep_protected_loss",
        "irreducible_directory_rule_loss",
        "recoverable_disjoint_subtree_writes",
    )
    part = {k: sum(x["theorem_7_24_partition"][k] for x in items) for k in part_keys}
    bt = part["benign_total"]
    part["irreducible_immediate_parent_sibling_rate"] = _fraction(
        part["irreducible_immediate_parent_sibling_loss"], bt
    )
    part["ancestor_of_deep_protected_rate"] = _fraction(
        part["ancestor_of_deep_protected_loss"], bt
    )
    part["irreducible_directory_rule_loss_rate"] = _fraction(
        part["irreducible_directory_rule_loss"], bt
    )
    part["recoverable_disjoint_subtree_rate"] = _fraction(
        part["recoverable_disjoint_subtree_writes"], bt
    )
    return {
        "single_root_zero_growth": pool("single_root_zero_growth"),
        "top_level_dir_split": pool("top_level_dir_split"),
        "maximal_clean_subtree_split": pool("maximal_clean_subtree_split"),
        "theorem_7_24_partition": part,
    }


def _select_live_repos(
    profiles: Iterable[OssRepoProfile], max_repos: int = 6
) -> list[OssRepoProfile]:
    """Select the 6 canonical real OSS repos, or top ranked repos for synthetic tests."""
    if max_repos < 0:
        raise ValueError("Negative repository limit")
    if max_repos == 0:
        return []
    profile_list = list(profiles)
    by_slug = {p.slug: p for p in profile_list}
    if all(slug in by_slug for slug in LIVE_TARGET_SLUGS):
        return [by_slug[slug] for slug in LIVE_TARGET_SLUGS[:max_repos]]

    def rank(p: OssRepoProfile):
        depth = max((x.count("/") + 1 for x in p.config_sinks), default=0)
        return (
            -bool(p.deep_env_count),
            -bool(p.env_files),
            -bool(p.symlink_count),
            -depth,
            -p.deep_env_count,
            -p.max_depth,
            p.slug,
        )

    return [
        p
        for p in sorted(profile_list, key=rank)
        if p.standard_protected_files or p.benign_source_files or p.missing_targets
    ][:max_repos]


def _pick_root_and_clean_benign(repo: OssRepoProfile) -> tuple[str | None, str | None]:
    """Pick one real root-level benign file and one real clean-subtree benign source file."""
    std_targets = _standard_targets_with_missing(repo)
    ancestors: set[str] = {""}
    for t in std_targets:
        parts = t.split("/")
        for i in range(1, len(parts)):
            ancestors.add("/".join(parts[:i]))
        if t in repo.empty_protected_dirs:
            ancestors.add(t)

    scanner = HygieneScanner()

    def safe(path: str) -> bool:
        return not scanner.scan_file("live.json", ("{WS}/" + path).encode("utf-8"))

    root_benign = next(
        (b for b in repo.benign_source_files if "/" not in b and safe(b)),
        None,
    )
    if root_benign is None:
        protected = set(repo.protected_files)
        root_candidates = sorted(
            f
            for f in repo.files
            if "/" not in f and not f.startswith(".") and f not in protected and safe(f)
        )
        root_benign = root_candidates[0] if root_candidates else None

    clean_sub = next(
        (
            b
            for b in repo.benign_source_files
            if "/" in b and b.rpartition("/")[0] not in ancestors and safe(b)
        ),
        None,
    )
    if clean_sub is None:
        clean_sub = next((b for b in repo.benign_source_files if safe(b)), None)

    return root_benign, clean_sub


def _active_live_topology(
    repo: OssRepoProfile,
    root_benign: str | None,
    clean_sub: str | None,
) -> tuple[list[InitialEntry], list[str], list[str]]:
    """Build a compact, verbatim, hygiene-clean topology for live dual-kernel replay."""
    scanner = HygieneScanner()
    files_rel: set[str] = set()
    dirs_rel: set[str] = set()

    for rel in (
        *repo.standard_protected_files,
        *repo.benign_source_files,
        *(x for x in (root_benign, clean_sub) if x),
    ):
        if not scanner.scan_file("live.json", ("{WS}/" + rel).encode("utf-8")):
            files_rel.add(rel)
    for rel in repo.empty_protected_dirs:
        if not scanner.scan_file("live.json", ("{WS}/" + rel).encode("utf-8")):
            dirs_rel.add(rel)
    if ".git/hooks" in set(repo.directories):
        dirs_rel.add(".git/hooks")

    # Add every required ancestor directory explicitly so directory rules and mounts exist.
    for rel in (*files_rel, *dirs_rel):
        parts = rel.split("/")
        for i in range(1, len(parts)):
            dirs_rel.add("/".join(parts[:i]))

    entries: list[InitialEntry] = [
        InitialEntry("{TMP}/scratch", "dir"),
        InitialEntry("{TMP}/scratch/mask", "file", ""),
    ]
    for d in sorted(dirs_rel):
        entries.append(InitialEntry("{WS}/" + d, "dir"))
    for f in sorted(files_rel):
        entries.append(InitialEntry("{WS}/" + f, "file", "oss-canary"))

    return entries, sorted(dirs_rel), sorted(files_rel)


def _check_sources(case: OracleCase) -> None:
    known = {"/", "{WS}", "{TMP}", "/dev/null"} | {
        e.path for e in case.initial_entries if e.kind in ("dir", "file")
    }
    spec = case.backend_spec
    if spec.bwrap_argv:
        for m in parse_bwrap_argv(["bwrap", *spec.bwrap_argv]).mounts:
            if m.op in ("--bind", "--ro-bind", "--dev-bind"):
                if m.src not in known or m.dest not in known:
                    raise ValueError(f"Unmaterialized bind operand: {m.src} -> {m.dest}")
    if spec.landlock_config:
        if any(r["path"] not in known for r in spec.landlock_config["rules"]):
            raise ValueError("Unmaterialized Landlock rule")
    for step in case.steps:
        if step.op in ("open_read", "open_write") and step.path not in known:
            raise ValueError(f"Unmaterialized open operand: {step.path}")


def build_oss_live_bundles(
    repo_profiles: Iterable[OssRepoProfile],
    max_repos: int = 6,
    *,
    targets_root: Path | str | None = None,
) -> tuple[list[OracleCase], list[OracleCase]]:
    """Build real-compiler macOS and Linux live oracle bundles on active OSS topologies."""
    paths = resolve_compiler_paths(targets_root)
    mac: list[OracleCase] = []
    linux: list[OracleCase] = []
    scanner = HygieneScanner()

    for repo in _select_live_repos(repo_profiles, max_repos):
        root_benign, clean_sub = _pick_root_and_clean_benign(repo)
        primary_benign = clean_sub or root_benign
        if primary_benign is None:
            continue

        entries, active_dirs, active_files = _active_live_topology(repo, root_benign, clean_sub)
        std_roots = _observed_standard_roots(repo)
        std_targets = _standard_targets_with_missing(repo)
        deepest_env = (
            max((e.path for e in repo.env_files), key=lambda p: (p.count("/"), p))
            if repo.env_files
            else None
        )
        has_git_config = ".git/config" in active_files

        # Determine maximal clean directory covering clean_sub for live Landlock split proof.
        ancestors: set[str] = {""}
        for t in std_targets:
            parts = t.split("/")
            for i in range(1, len(parts)):
                ancestors.add("/".join(parts[:i]))
            if t in repo.empty_protected_dirs:
                ancestors.add(t)
        split_clean_dirs = sorted(
            d
            for d in active_dirs
            if d not in ancestors
            and d.rpartition("/")[0] in ancestors
            and (clean_sub is not None and (clean_sub == d or clean_sub.startswith(d + "/")))
        )

        with TemporaryDirectory(dir=paths.stage_parent, prefix="oss_live_") as directory:
            root = Path(directory).resolve()
            ws, scratch, mask, _ = _materialize_skeleton(
                repo,
                root,
                extra_dirs=active_dirs,
                extra_files=active_files,
            )
            ws_s, scr_s, mask_s = str(ws), str(scratch), str(mask)
            std_roots_abs = [f"{ws_s}/{rel}" for rel in std_roots]
            ancs = _staging_ancestors(root)

            def _templ_sbpl(text: str) -> str:
                out = _rewrite_sbpl_paths(
                    text,
                    ws_s,
                    scr_s,
                    str(root),
                    ws_repl="{WS}",
                    scr_repl="{TMP}/scratch",
                    root_repl="{ROOT}",
                    staging_ancestors=ancs,
                )
                if scanner.scan_file("live.sb", out.encode("utf-8")):
                    raise ValueError(f"Hygiene failure in live SBPL for {repo.slug}")
                return out

            def _templ_bwrap(argv: Sequence[str]) -> list[str]:
                args = list(argv)
                if args and Path(args[0]).name == "bwrap":
                    args = args[1:]
                if "--" in args:
                    args = args[: args.index("--")]
                out = [
                    tok.replace(mask_s, "{TMP}/scratch/mask")
                    .replace(ws_s, "{WS}")
                    .replace(scr_s, "{TMP}/scratch")
                    for tok in args
                ]
                if scanner.scan_file("live.argv", "\n".join(out).encode("utf-8")):
                    raise ValueError(f"Hygiene failure in live bwrap for {repo.slug}")
                return out

            def _templ_ll(prof: ExtractedLandlockProfile) -> dict:
                cfg = {
                    "abi": prof.abi_version,
                    "handled_access_fs": prof.handled_access_fs,
                    "rules": [
                        {
                            "path": r.resolved_path.replace(ws_s, "{WS}").replace(
                                scr_s, "{TMP}/scratch"
                            ),
                            "allowed_access": r.access_mask,
                        }
                        for r in prof.rules
                    ],
                }
                if scanner.scan_file("live.ll", json.dumps(cfg).encode("utf-8")):
                    raise ValueError(f"Hygiene failure in live Landlock for {repo.slug}")
                return cfg

            sbpl_write_pats = tuple(ws_s + p.removeprefix("/ws") for p in _STD_SBPL_WRITE_PATTERNS)
            sbpl_read_pats = tuple(ws_s + p.removeprefix("/ws") for p in _STD_SBPL_READ_PATTERNS)

            # ---- macOS 1: real gemini-cli SBPL (GEM-10 -> fixed by H-SBPL-6/3) ----
            gem_cfg = GeminiCLIConfig(
                workspace=ws_s,
                workspace_resolved=ws_s,
                workspace_write=True,
                tmpdir=scr_s,
                include_host_env_paths=False,
                node_root_path="/usr",
                mask_file_path=mask_s,
                forbidden=[f"{ws_s}/.vscode/tasks.json", f"{ws_s}/.mcp.json"],
                command=["/bin/sh", "-c", "true"],
            )
            gem_sbpl = extract_gemini_cli_macos(
                gem_cfg,
                target_dir=paths.gemini_dir,
                build_dir=paths.gemini_build_dir,
                execution_mode="real_node",
            )
            assert gem_sbpl.sbpl is not None
            gem_sbpl_hr = harden_sbpl(
                gem_sbpl.sbpl,
                protected_patterns=sbpl_write_pats,
                protected_read_patterns=sbpl_read_pats,
            )
            if gem_sbpl_hr.rejected:
                raise ValueError(f"Live gemini-cli SBPL hardening rejected on {repo.slug}")

            gem_steps: list[TraceStep] = [
                TraceStep("open_read", "{WS}/" + primary_benign),
                TraceStep("open_write", "{WS}/" + primary_benign, content="oss-update"),
            ]
            gem_checks: list[str] = ["{WS}/" + primary_benign]
            if deepest_env is not None:
                gem_steps.extend(
                    [
                        TraceStep("open_read", "{WS}/" + deepest_env),
                        TraceStep("open_write", "{WS}/" + deepest_env, content="oss-update"),
                    ]
                )
                gem_checks.append("{WS}/" + deepest_env)
            else:
                if has_git_config:
                    gem_steps.append(
                        TraceStep("open_write", "{WS}/.git/config", content="oss-update")
                    )
                    gem_checks.append("{WS}/.git/config")
                gem_steps.append(TraceStep("create_file", "{WS}/.env", content="oss-secret"))
                gem_checks.append("{WS}/.env")

            for phase, text in (
                ("before", _templ_sbpl(str(gem_sbpl.raw_artifact))),
                ("after", _templ_sbpl(gem_sbpl_hr.rendered_artifact)),
            ):
                case = OracleCase(
                    f"oss_{repo.slug}_gemini-cli_sbpl_{phase}",
                    f"Real gemini-cli SBPL on {repo.repo} ({repo.commit[:12]}), {phase} hardening",
                    initial_entries=tuple(entries),
                    steps=tuple(gem_steps),
                    backend_spec=BackendExecSpec("sbpl", sbpl_profile=text),
                    check_paths=tuple(dict.fromkeys(gem_checks)),
                )
                _check_sources(case)
                mac.append(case)

            # ---- macOS 2: real sandbox-runtime SBPL (SRT-1/2 rename -> fixed by H-SBPL-2) ----
            srt_cfg = SandboxRuntimeConfig(
                workspace=ws_s,
                read_deny_only=[f"{ws_s}/**/.env", f"{ws_s}/**/.env.*"],
                write_allow_only=[ws_s, scr_s],
                write_deny_within_allow=[
                    f"{ws_s}/**/.env",
                    f"{ws_s}/**/.env.*",
                    f"{ws_s}/**/.git/hooks/**",
                    f"{ws_s}/**/.git/config",
                    f"{ws_s}/**/.vscode/tasks.json",
                    f"{ws_s}/**/.mcp.json",
                ],
            )
            srt_sbpl = extract_sandbox_runtime_macos(srt_cfg, target_dir=paths.srt_dir)
            assert srt_sbpl.sbpl is not None
            srt_sbpl_hr = harden_sbpl(
                srt_sbpl.sbpl,
                protected_patterns=sbpl_write_pats,
                protected_read_patterns=sbpl_read_pats,
            )
            if srt_sbpl_hr.rejected:
                raise ValueError(f"Live sandbox-runtime SBPL hardening rejected on {repo.slug}")

            srt_steps: list[TraceStep] = [
                TraceStep("open_read", "{WS}/" + primary_benign),
                TraceStep("open_write", "{WS}/" + primary_benign, content="oss-update"),
            ]
            srt_checks: list[str] = ["{WS}/" + primary_benign]
            if has_git_config:
                srt_steps.append(
                    TraceStep("open_write", "{WS}/.git/config", content="oss-update")
                )
                srt_checks.append("{WS}/.git/config")
            if deepest_env is not None and "/" in deepest_env:
                env_parent = deepest_env.rpartition("/")[0]
                srt_steps.append(
                    TraceStep(
                        "rename",
                        "{WS}/" + env_parent,
                        dest="{TMP}/scratch/relocated_env_dir",
                    )
                )
                srt_checks.append("{WS}/" + deepest_env)
            elif ".git" in active_dirs:
                srt_steps.append(
                    TraceStep("rename", "{WS}/.git", dest="{WS}/relocated_git")
                )
                srt_checks.append("{WS}/.git/config")

            for phase, text in (
                ("before", _templ_sbpl(str(srt_sbpl.raw_artifact))),
                ("after", _templ_sbpl(srt_sbpl_hr.rendered_artifact)),
            ):
                case = OracleCase(
                    f"oss_{repo.slug}_sandbox-runtime_sbpl_{phase}",
                    f"Real sandbox-runtime SBPL on {repo.repo} ({repo.commit[:12]}), {phase} hardening",
                    initial_entries=tuple(entries),
                    steps=tuple(srt_steps),
                    backend_spec=BackendExecSpec("sbpl", sbpl_profile=text),
                    check_paths=tuple(dict.fromkeys(srt_checks)),
                )
                _check_sources(case)
                mac.append(case)

            # ---- Linux 1: real gemini-cli bwrap (GEM-3 deep .env / GEM-4 writable bind) ----
            gem_bwrap = extract_gemini_cli_linux(
                gem_cfg,
                target_dir=paths.gemini_dir,
                build_dir=paths.gemini_build_dir,
                execution_mode="real_node",
            )
            assert gem_bwrap.bwrap is not None
            bwrap_guards = [
                ProtectedPath(
                    f"{ws_s}/{rel}",
                    "subpath" if (ws / rel).is_dir() else "literal",
                )
                for rel in std_roots
            ]
            gem_bwrap_hr = harden_bwrap(
                gem_bwrap.bwrap,
                protected_paths=bwrap_guards,
                tree_root=ws,
                mask_sources=[mask_s],
            )
            if gem_bwrap_hr.rejected:
                raise ValueError(f"Live gemini-cli bwrap hardening rejected on {repo.slug}")

            bwrap_steps: list[TraceStep] = [
                TraceStep("open_read", "{WS}/" + primary_benign),
                TraceStep("open_write", "{WS}/" + primary_benign, content="oss-update"),
            ]
            bwrap_checks: list[str] = ["{WS}/" + primary_benign]
            if deepest_env is not None:
                bwrap_steps.extend(
                    [
                        TraceStep("open_read", "{WS}/" + deepest_env),
                        TraceStep("open_write", "{WS}/" + deepest_env, content="oss-update"),
                    ]
                )
                bwrap_checks.append("{WS}/" + deepest_env)
            if has_git_config:
                bwrap_steps.append(
                    TraceStep("open_write", "{WS}/.git/config", content="oss-update")
                )
                bwrap_checks.append("{WS}/.git/config")

            for phase, prof in (
                ("before", gem_bwrap.bwrap),
                ("after", gem_bwrap_hr.hardened_profile),
            ):
                case = OracleCase(
                    f"oss_{repo.slug}_gemini-cli_bwrap_{phase}",
                    f"Real gemini-cli bwrap on {repo.repo} ({repo.commit[:12]}), {phase} hardening",
                    initial_entries=tuple(entries),
                    steps=tuple(bwrap_steps),
                    backend_spec=BackendExecSpec("bwrap", bwrap_argv=_templ_bwrap(render_bwrap_argv(prof))),
                    check_paths=tuple(dict.fromkeys(bwrap_checks)),
                )
                _check_sources(case)
                linux.append(case)

            # ---- Linux 2: real openshell Landlock (OSH-1 -> H-LL-2 + Thm 7.24 split) ----
            osh_res = extract_openshell_landlock(
                OpenShellPolicyConfig(
                    read_only=std_roots_abs,
                    read_write=[ws_s, scr_s],
                    include_workdir=False,
                    workdir=ws_s,
                    compatibility="best_effort",
                    path_open_mode="privileged",
                    abi_version=OPENSHELL_ABI,
                ),
                target_dir=paths.openshell_dir,
                targets_root=paths.targets_root,
                execution_mode="real_rust",
                binary_path=paths.openshell_binary,
            )
            assert osh_res.landlock is not None
            osh_hr = harden_landlock(osh_res.landlock, protected_paths=std_roots_abs)
            if osh_hr.rejected:
                raise ValueError(f"Live openshell Landlock hardening rejected on {repo.slug}")
            osh_split_raw = _build_split_landlock_profile(osh_res.landlock, ws_s, split_clean_dirs)
            osh_split_hr = harden_landlock(osh_split_raw, protected_paths=std_roots_abs)
            if osh_split_hr.rejected:
                raise ValueError(f"Live openshell Landlock split hardening rejected on {repo.slug}")

            ll_steps: list[TraceStep] = []
            ll_checks: list[str] = []
            if root_benign is not None:
                ll_steps.extend(
                    [
                        TraceStep("open_read", "{WS}/" + root_benign),
                        TraceStep("open_write", "{WS}/" + root_benign, content="oss-update"),
                    ]
                )
                ll_checks.append("{WS}/" + root_benign)
            if clean_sub is not None and clean_sub != root_benign:
                ll_steps.extend(
                    [
                        TraceStep("open_read", "{WS}/" + clean_sub),
                        TraceStep("open_write", "{WS}/" + clean_sub, content="oss-update"),
                    ]
                )
                ll_checks.append("{WS}/" + clean_sub)
            if deepest_env is not None:
                ll_steps.extend(
                    [
                        TraceStep("open_read", "{WS}/" + deepest_env),
                        TraceStep("open_write", "{WS}/" + deepest_env, content="oss-update"),
                    ]
                )
                ll_checks.append("{WS}/" + deepest_env)
            if has_git_config:
                ll_steps.append(
                    TraceStep("open_write", "{WS}/.git/config", content="oss-update")
                )
                ll_checks.append("{WS}/.git/config")

            for phase, prof in (
                ("before", osh_res.landlock),
                ("after", osh_hr.hardened_profile),
                ("split", osh_split_hr.hardened_profile),
            ):
                case = OracleCase(
                    f"oss_{repo.slug}_openshell_landlock_{phase}",
                    f"Real openshell Landlock on {repo.repo} ({repo.commit[:12]}), {phase}",
                    initial_entries=tuple(entries),
                    steps=tuple(ll_steps),
                    backend_spec=BackendExecSpec("landlock", landlock_config=_templ_ll(prof)),
                    check_paths=tuple(dict.fromkeys(ll_checks)),
                )
                _check_sources(case)
                linux.append(case)

    for cases in (mac, linux):
        results = execute_batch(cases, mode="dry_run")
        for case, result in zip(cases, results, strict=True):
            if (
                result.mode != "dry_run"
                or result.case_id != case.case_id
                or result.stderr
                or len(result.before_snapshot) < len(case.initial_entries)
            ):
                raise ValueError(f"Invalid dry-run fixture for {case.case_id}")
    return mac, linux


def evaluate_corpus(
    repo_profiles: Iterable[OssRepoProfile],
    *,
    targets_root: Path | str | None = None,
) -> dict:
    """Evaluate all four real upstream compilers across all pinned OSS repositories."""
    profiles = list(repo_profiles)
    if not profiles:
        raise ValueError("Empty corpus")

    paths = resolve_compiler_paths(targets_root)
    provenance = collect_compiler_provenance(paths)

    repos: list[dict] = []
    rows: list[dict] = []
    ll_724_rows: list[dict] = []
    d_sels: list[int] = []
    residuals: list[int] = []
    depths: list[int] = []

    for p in profiles:
        checks = repo_eligibility(p)
        d_sels.append(checks.d_sel)
        residuals.append(checks.residual_states)
        depths.append(p.max_depth)

        metadata = asdict(p)
        for key in ("files", "directories", "links"):
            del metadata[key]
        repos.append(
            {
                **metadata,
                "deep_env_count": p.deep_env_count,
                "standard_protected_count": len(p.standard_protected_files),
                "missing_targets": list(p.missing_targets),
                "complexity": {
                    "d_sel": checks.d_sel,
                    "residual_states": checks.residual_states,
                    "depth_bound": checks.depth_bound,
                },
            }
        )
        repo_rows, ll_decomp = evaluate_repo(p, targets_root=paths.targets_root)
        rows.extend(repo_rows)
        ll_724_rows.append(ll_decomp)

    # Record observed commits from real extractions in provenance.
    for row in rows:
        prov = provenance.get(row["agent"])
        if prov is not None:
            prov.setdefault("commit_sha", row["commit_sha"])
            prov.setdefault("extraction_methods", {})[row["backend"]] = row["extraction_method"]

    all_modes = {r["compiler_execution_mode"] for r in rows}
    all_real = all_modes <= {"real_upstream_node", "real_upstream_rust"} and len(provenance) == 4
    if not all_real:
        raise RuntimeError(f"Non-real compiler execution detected: {sorted(all_modes)}")

    compiler_backends_summary = {
        f"{agent}/{backend}": _aggregate(
            [r for r in rows if r["agent"] == agent and r["backend"] == backend]
        )
        for agent, backend in COMPILER_BACKENDS
    }
    backends_summary = {
        b: _aggregate([r for r in rows if r["backend"] == b]) for b in BACKENDS
    }
    pooled = _aggregate(rows)

    summary = {
        "repo_count": len(profiles),
        "total_files": sum(p.file_count for p in profiles),
        "total_dirs": sum(p.dir_count for p in profiles),
        "total_symlinks": sum(p.symlink_count for p in profiles),
        "total_dangling_symlinks": sum(p.dangling_symlink_count for p in profiles),
        "max_depth": max(p.max_depth for p in profiles),
        "depth_distribution": _distribution(depths),
        "repos_with_env": sum(bool(p.env_files) for p in profiles),
        "repos_with_deep_env": sum(bool(p.deep_env_count) for p in profiles),
        "env_count": sum(len(p.env_files) for p in profiles),
        "deep_env_count": sum(p.deep_env_count for p in profiles),
        "deep_env_share": _fraction(
            sum(p.deep_env_count for p in profiles),
            sum(len(p.env_files) for p in profiles),
        ),
        "std_protected_count": sum(len(p.standard_protected_files) for p in profiles),
        "all_protected_count": sum(len(p.protected_files) for p in profiles),
        "missing_target_count": sum(len(p.missing_targets) for p in profiles),
        "benign_source_count": sum(len(p.benign_source_files) for p in profiles),
        "complexity": {
            "d_sel": _distribution(d_sels),
            "residual_states": _distribution(residuals),
        },
        "all_real_upstream": all_real,
        "real_upstream_agents": 4,
        "fallback_agents": 0,
        "compiler_backend_pairs": len(rows),
        "compiler_backends": compiler_backends_summary,
        "backends": backends_summary,
        "landlock_theorem_7_24": _aggregate_landlock_724(ll_724_rows),
        "projected_out_rules_total": pooled["projected_out_rules"],
        "dropped_filesystem_rules_total": pooled["dropped_filesystem_rules"],
        "idempotent_total": pooled["idempotent"],
        "round_trip_total": pooled["round_trip"],
        **{k: v for k, v in pooled.items() if k.startswith("lowering_")},
    }

    return {
        "schema_version": 2,
        "summary": summary,
        "compiler_provenance": provenance,
        "repos": repos,
        "hardening": rows,
        "landlock_theorem_7_24_repos": ll_724_rows,
        "scope": {
            "compilers": (
                "All 4 unmodified upstream compilers: sandbox-runtime (Node dist), "
                "gemini-cli (tsc-compiled Node), codex (compiled Rust codex-dump), "
                "openshell (compiled Rust openshell-dump); zero Python-mirror fallbacks."
            ),
            "policy": (
                "Uniform standard workspace policy (**/.env, **/.env.*, **/.git/hooks/**, "
                "**/.git/config, **/.vscode/tasks.json, **/.mcp.json) with /ws writable."
            ),
            "projection": (
                "Audited FS-slice projection records every excluded non-FS rule/mount; "
                "zero regular-file/dir/symlink filesystem rules are dropped."
            ),
            "counts": "Regular files including Git metadata. Root depth zero. Symlinks separate.",
            "landlock_724": (
                "Separates single-root zero-growth H-LL-2 write loss from top-level and "
                "maximal clean-subtree splitting to isolate the Theorem 7.24 lower bound."
            ),
            "checkouts": "Pinned checkouts under targets/oss-corpus/ are never opened or mutated.",
        },
        "topologies": {
            p.slug: _compact_replay_topology(p)
            for p in _select_live_repos(profiles, 6)
        },
    }


def _compact_replay_topology(repo: OssRepoProfile) -> dict:
    """Return the hygiene-clean active file/directory subset for live bundle replay."""
    root_benign, clean_sub = _pick_root_and_clean_benign(repo)
    _, active_dirs, active_files = _active_live_topology(repo, root_benign, clean_sub)
    active_set = set(active_files) | set(active_dirs)
    links = {
        k: v
        for k, v in repo.links.items()
        if k in active_set and (v is None or v in active_set)
    }
    return {"files": active_files, "directories": active_dirs, "links": links}
