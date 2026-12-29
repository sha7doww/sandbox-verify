"""Google `gemini-cli` macOS Seatbelt and Linux Bubblewrap policy extractor.

Supports two execution modes:
- `"real_node"` / `"auto"` (default when pre-compiled upstream JS exists under
  `targets/.build/gemini-cli/`): executes the UNMODIFIED `tsc`-compiled
  upstream JavaScript (`sandbox/macos/seatbeltArgsBuilder.js` and
  `sandbox/linux/bwrapArgsBuilder.js`) directly inside Node.js via
  `gemini_cli_node.mjs` using ESM `module.registerHooks` for link-time stubs
  of unrelated non-sandbox packages. NEVER invokes `/usr/bin/sandbox-exec` or
  `bwrap`.
- `"mirror"` (and `"auto"` fallback when `targets/.build/gemini-cli/` is absent):
  executes the Stage-1 Python compiler mirror grounded in pinned
  `targets/gemini-cli/packages/core/src/sandbox/{macos,linux}/`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import tempfile
from typing import Any, Literal

from sandbox_verify.extractors.ast_types import (
    SourceProvenance,
    TargetExtractionResult,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl

DEFAULT_GEMINI_COMMIT = "84cf74b131c2fce9c57d6f7aa7fff2602149b146"

ExecutionMode = Literal["auto", "real_node", "mirror"]
_VALID_EXECUTION_MODES: frozenset[str] = frozenset({"auto", "real_node", "mirror"})

# Matches `GOVERNANCE_FILES` and `SECRET_FILES` verified in
# `bwrapArgsBuilder.test.ts` and `seatbeltArgsBuilder.test.ts`.
# Note: real upstream `services/sandboxManager.ts` orders these as
# (.gitignore, .geminiignore, .git); the Stage-1 Python mirror keeps its
# original order so differential checks surface the difference honestly.
GOVERNANCE_FILES: tuple[tuple[str, bool], ...] = (
    (".git", True),
    (".gitignore", False),
    (".geminiignore", False),
)

SECRET_FILES: tuple[str, ...] = (
    ".env",
    ".env.*",
)

BWRAP_SECRET_PRUNE_DIRS: frozenset[str] = frozenset(
    {".git", "node_modules", ".venv", "__pycache__", "dist", "build"}
)
BWRAP_SECRET_SCAN_MAXDEPTH = 3

_NODE_RUNNER_SCRIPT = Path(__file__).resolve().with_name("gemini_cli_node.mjs")


def _locate_manifest() -> tuple[Path, dict[str, Any]]:
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets-manifest.json"
        if candidate.is_file():
            return candidate, json.loads(candidate.read_text(encoding="utf-8"))
    return Path("targets-manifest.json"), {}


def _resolve_targets_root(manifest: dict[str, Any]) -> Path:
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        return Path(env_root)
    targets_root = manifest.get("targets_root")
    if targets_root and not str(targets_root).startswith("${"):
        candidate = Path(targets_root)
        if candidate.exists():
            return candidate
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets"
        if candidate.is_dir():
            return candidate
    return Path("targets")


def _resolve_gemini_target(target_dir: str | Path | None = None) -> tuple[Path, str]:
    _, manifest = _locate_manifest()
    repo_meta = manifest.get("repos", {}).get("gemini-cli", {})
    commit_sha = str(repo_meta.get("commit", DEFAULT_GEMINI_COMMIT))
    if target_dir is not None:
        return Path(target_dir), commit_sha
    return _resolve_targets_root(manifest) / "gemini-cli", commit_sha


def _resolve_gemini_build_dir(
    *,
    target_dir: str | Path | None = None,
    build_dir: str | Path | None = None,
) -> Path | None:
    """Locate pre-compiled `targets/.build/gemini-cli` without touching upstream files."""
    if build_dir is not None:
        p = Path(build_dir)
        return p if p.is_dir() else None

    if target_dir is not None:
        td = Path(target_dir)
        if (td / "sandbox" / "macos" / "seatbeltArgsBuilder.js").is_file():
            return td
        sibling_build = td.parent / ".build" / "gemini-cli"
        if (sibling_build / "sandbox" / "macos" / "seatbeltArgsBuilder.js").is_file():
            return sibling_build
        return None

    _, manifest = _locate_manifest()
    candidate = _resolve_targets_root(manifest) / ".build" / "gemini-cli"
    if (candidate / "sandbox" / "macos" / "seatbeltArgsBuilder.js").is_file():
        return candidate
    return None


def _resolve_node_binary(node_bin: str | None = None) -> str | None:
    if node_bin:
        return node_bin if Path(node_bin).is_file() else None
    for candidate in ("/opt/homebrew/bin/node", shutil.which("node")):
        if candidate and Path(candidate).is_file():
            return candidate
    return None


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _validate_execution_mode(execution_mode: str) -> None:
    if execution_mode not in _VALID_EXECUTION_MODES:
        raise ValueError(
            f"Unsupported execution_mode {execution_mode!r}; "
            f"expected one of {sorted(_VALID_EXECUTION_MODES)}"
        )


def _decode_js_template_literal(raw: str) -> str:
    """Decode JS template literal escapes (`\\\\`, `\\n`, `\\r`, `\\t`, `\\``)."""
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == "\\" and i + 1 < n:
            nxt = raw[i + 1]
            if nxt == "\\":
                out.append("\\")
            elif nxt == "n":
                out.append("\n")
            elif nxt == "r":
                out.append("\r")
            elif nxt == "t":
                out.append("\t")
            elif nxt == "`":
                out.append("`")
            elif nxt == "$":
                out.append("$")
            else:
                out.append("\\")
                out.append(nxt)
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def load_gemini_base_profiles(base_profile_ts: Path) -> tuple[str, str]:
    """Extract literal `BASE_SEATBELT_PROFILE` and `NETWORK_SEATBELT_PROFILE` from `baseProfile.ts`."""
    source = base_profile_ts.read_text(encoding="utf-8")
    base_match = re.search(
        r"export\s+const\s+BASE_SEATBELT_PROFILE\s*=\s*`((?:\\.|[^`])*)`;",
        source,
        re.DOTALL,
    )
    net_match = re.search(
        r"export\s+const\s+NETWORK_SEATBELT_PROFILE\s*=\s*`((?:\\.|[^`])*)`;",
        source,
        re.DOTALL,
    )
    if not base_match or not net_match:
        raise AssertionError(
            f"Failed to extract BASE/NETWORK_SEATBELT_PROFILE from {base_profile_ts}"
        )
    return (
        _decode_js_template_literal(base_match.group(1)),
        _decode_js_template_literal(net_match.group(1)),
    )


def _find_line(lines: list[str], needle: str, label: str) -> int:
    for idx, line in enumerate(lines, start=1):
        if needle in line:
            return idx
    raise AssertionError(f"Expected structural anchor {needle!r} not found in {label}")


def verify_gemini_seatbelt_source(seatbelt_ts: Path) -> list[SourceProvenance]:
    """Assert key structural properties against pinned `seatbeltArgsBuilder.ts`."""
    text = seatbelt_ts.read_text(encoding="utf-8")
    lines = text.splitlines()
    rel = "packages/core/src/sandbox/macos/seatbeltArgsBuilder.ts"

    tmpdir_line = _find_line(lines, "const tmpPath = resolveToRealPath(os.tmpdir());", rel)
    gov_line = _find_line(lines, "for (let i = 0; i < GOVERNANCE_FILES.length; i++)", rel)
    secret_line = _find_line(lines, "for (const secret of SECRET_FILES)", rel)
    double_escape_dot_line = _find_line(lines, r"replace(/\./g, '\\\\.')", rel)
    escape_regex_line = _find_line(lines, "function escapeRegex(str: string): string", rel)
    policy_read_line = _find_line(lines, "for (let i = 0; i < resolvedPaths.policyRead.length; i++)", rel)
    policy_write_line = _find_line(lines, "for (let i = 0; i < resolvedPaths.policyWrite.length; i++)", rel)
    forbidden_line = _find_line(lines, "const forbiddenPaths = resolvedPaths.forbidden;", rel)

    assert gov_line < secret_line < double_escape_dot_line < policy_read_line < policy_write_line < forbidden_line, (
        "Unexpected rule ordering in gemini-cli seatbeltArgsBuilder.ts"
    )
    assert "file-write-unlink" not in text, (
        "Upstream seatbeltArgsBuilder.ts changed: file-write-unlink is now present"
    )

    return [
        SourceProvenance(
            file="packages/core/src/sandbox/macos/baseProfile.ts",
            start_line=13,
            end_line=248,
            symbol="BASE_SEATBELT_PROFILE / NETWORK_SEATBELT_PROFILE",
            note="Loaded verbatim from pinned baseProfile.ts",
        ),
        SourceProvenance(
            file=rel,
            start_line=tmpdir_line,
            end_line=tmpdir_line + 1,
            symbol="buildSeatbeltProfile (os.tmpdir)",
            note="Grants read/write access to resolved os.tmpdir()",
        ),
        SourceProvenance(
            file=rel,
            start_line=gov_line,
            end_line=secret_line + 15,
            symbol="buildSeatbeltProfile (GOVERNANCE_FILES + SECRET_FILES)",
            note="Emits governance and secret denies with zero ancestor file-write-unlink denies",
        ),
        SourceProvenance(
            file=rel,
            start_line=double_escape_dot_line,
            end_line=escape_regex_line + 13,
            symbol="buildSeatbeltProfile (SECRET_FILES double-escaped raw regex / GEM-10)",
            note='Uses JS "\\\\." inside raw SBPL #"..." regex literals, emitting \\\\. which matches a literal backslash on macOS libsandbox',
        ),
        SourceProvenance(
            file=rel,
            start_line=policy_read_line,
            end_line=policy_write_line + 16,
            symbol="buildSeatbeltProfile (policyRead / policyWrite)",
            note="Emitted AFTER SECRET_FILES and GOVERNANCE_FILES (Seatbelt last-match-wins)",
        ),
    ]


def verify_gemini_bwrap_source(bwrap_ts: Path) -> list[SourceProvenance]:
    """Assert key structural properties against pinned `bwrapArgsBuilder.ts`."""
    text = bwrap_ts.read_text(encoding="utf-8")
    lines = text.splitlines()
    rel = "packages/core/src/sandbox/linux/bwrapArgsBuilder.ts"

    policy_allowed_line = _find_line(lines, "const parent = dirname(allowedPath);", rel)
    forbidden_skip_line = _find_line(lines, "if (!fs.existsSync(p)) continue;", rel)
    maxdepth_line = _find_line(lines, "'-maxdepth',", rel)
    assert "'3'" in lines[maxdepth_line], "Expected -maxdepth 3 in bwrapArgsBuilder.ts"
    mask_bind_line = _find_line(
        lines,
        "mounts.push({ type: '--bind', src: maskFilePath, dest: file.trim() });",
        rel,
    )
    sort_line = _find_line(
        lines,
        "mounts.sort((a, b) => a.dest.length - b.dest.length);",
        rel,
    )

    return [
        SourceProvenance(
            file=rel,
            start_line=policy_allowed_line - 4,
            end_line=policy_allowed_line + 5,
            symbol="buildBwrapArgs (policyAllowed missing widening)",
            note="Non-existent policyAllowed widens mount to dirname(allowedPath)",
        ),
        SourceProvenance(
            file=rel,
            start_line=forbidden_skip_line - 1,
            end_line=forbidden_skip_line + 9,
            symbol="buildBwrapArgs (forbidden skip)",
            note="Non-existent forbidden paths skipped via !fs.existsSync(p)",
        ),
        SourceProvenance(
            file=rel,
            start_line=maxdepth_line - 2,
            end_line=mask_bind_line + 2,
            symbol="buildBwrapArgs (secret scan + maskFilePath)",
            note="find -maxdepth 3 scans .env/.env.* and masks via writable --bind maskFilePath",
        ),
        SourceProvenance(
            file=rel,
            start_line=sort_line,
            end_line=sort_line + 12,
            symbol="buildBwrapArgs (dest.length mount sort)",
            note="Sorts all mounts by dest.length before emitting bwrap flags",
        ),
    ]


def _escape_scheme_string(s: str) -> str:
    return re.sub(r'[\\"]', lambda m: "\\" + m.group(0), s)


def _escape_sbpl_regex(s: str) -> str:
    def repl(m: re.Match[str]) -> str:
        c = m.group(0)
        if c == '"':
            return '\\"'
        if c == "\\":
            return "\\\\\\\\"
        return "\\\\" + c

    return re.sub(r'[.*+?^${}()|[\]\\"]', repl, s)


def _resolve_to_real_path(p: str) -> str:
    try:
        if os.path.exists(p) or os.path.islink(p):
            return os.path.realpath(p)
    except OSError:
        pass
    return p


def _is_subpath(parent: str, child: str) -> bool:
    p = posixpath.normpath(parent)
    c = posixpath.normpath(child)
    if p == c:
        return True
    if p == "/":
        return c.startswith("/")
    return c.startswith(p + "/")


def _is_path_explicitly_allowed(
    file_path: str, real_file_path: str, policy_write: list[str]
) -> bool:
    return any(
        p == file_path
        or p == real_file_path
        or _is_subpath(p, file_path)
        or _is_subpath(p, real_file_path)
        for p in policy_write
    )


def _to_path_key(p: str) -> str:
    return posixpath.normpath(p)


@dataclass
class GeminiCLIConfig:
    """Declarative sandbox configuration for `gemini-cli` macOS/Linux builders."""

    workspace: str
    workspace_resolved: str | None = None
    workspace_write: bool = True
    network_access: bool = False
    policy_allowed: list[str] = field(default_factory=list)
    global_includes: list[str] = field(default_factory=list)
    policy_read: list[str] = field(default_factory=list)
    policy_write: list[str] = field(default_factory=list)
    forbidden: list[str] = field(default_factory=list)
    worktree_git_dir: str | None = None
    main_git_dir: str | None = None
    # macOS-specific knobs
    tmpdir: str | None = None
    include_host_env_paths: bool = False
    node_root_path: str | None = None
    env_path: str | None = None
    # Linux-specific knobs
    mask_file_path: str = "/tmp/gemini-cli-mask"
    is_read_only_command: bool = False
    command: list[str] = field(default_factory=list)


def _build_node_resolved_paths(
    config: GeminiCLIConfig, ws_orig: str, ws_resolved: str
) -> dict[str, Any]:
    resolved_paths: dict[str, Any] = {
        "workspace": {"original": ws_orig, "resolved": ws_resolved},
        "forbidden": list(config.forbidden),
        "globalIncludes": list(config.global_includes),
        "policyAllowed": list(config.policy_allowed),
        "policyRead": list(config.policy_read),
        "policyWrite": list(config.policy_write),
    }
    if config.worktree_git_dir or config.main_git_dir:
        git_wt: dict[str, str] = {}
        if config.worktree_git_dir:
            git_wt["worktreeGitDir"] = config.worktree_git_dir
        if config.main_git_dir:
            git_wt["mainGitDir"] = config.main_git_dir
        resolved_paths["gitWorktree"] = git_wt
    return resolved_paths


def _invoke_gemini_node_compiler(
    *,
    backend: Literal["sbpl", "bwrap"],
    build_root: Path,
    node_executable: str,
    payload: dict[str, Any],
) -> dict[str, Any]:
    if not _NODE_RUNNER_SCRIPT.is_file():
        raise FileNotFoundError(f"gemini-cli Node runner script missing: {_NODE_RUNNER_SCRIPT}")
    proc = subprocess.run(
        [node_executable, str(_NODE_RUNNER_SCRIPT)],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Real upstream gemini-cli Node runner ({backend}) failed with exit code "
            f"{proc.returncode} (build_root={build_root.name}):\n{proc.stderr}"
        )
    data = json.loads(proc.stdout)
    if data.get("backend") != backend:
        raise RuntimeError(
            f"Unexpected backend in gemini-cli Node runner output: {data.get('backend')!r}"
        )
    return data


def _extract_gemini_cli_macos_real_node(
    config: GeminiCLIConfig,
    *,
    gemini_root: Path,
    build_root: Path,
    commit_sha: str,
    node_executable: str,
) -> TargetExtractionResult:
    entry_js = build_root / "sandbox" / "macos" / "seatbeltArgsBuilder.js"
    base_js = build_root / "sandbox" / "macos" / "baseProfile.js"
    if not entry_js.is_file():
        raise FileNotFoundError(f"Compiled upstream seatbeltArgsBuilder.js missing: {entry_js}")

    ws_orig = config.workspace
    ws_resolved = (
        config.workspace_resolved
        if config.workspace_resolved is not None
        else _resolve_to_real_path(ws_orig)
    )
    tmp_path = _resolve_to_real_path(config.tmpdir or tempfile.gettempdir())

    payload: dict[str, Any] = {
        "buildRoot": str(build_root.resolve()),
        "backend": "sbpl",
        "resolvedPaths": _build_node_resolved_paths(config, ws_orig, ws_resolved),
        "workspaceWrite": config.workspace_write,
        "networkAccess": config.network_access,
        "tmpdir": tmp_path,
        "includeHostEnvPaths": config.include_host_env_paths,
    }
    if config.node_root_path is not None:
        payload["nodeRootPath"] = config.node_root_path
    if config.env_path is not None:
        payload["envPath"] = config.env_path

    node_out = _invoke_gemini_node_compiler(
        backend="sbpl",
        build_root=build_root,
        node_executable=node_executable,
        payload=payload,
    )
    profile_text: str = node_out["profile"]
    parsed = parse_sbpl(profile_text)

    entry_sha = _sha256_file(entry_js)
    base_sha = _sha256_file(base_js) if base_js.is_file() else None

    provenance: list[SourceProvenance] = [
        SourceProvenance(
            file=".build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js",
            symbol="buildSeatbeltProfile",
            note=(
                f"Executed unmodified tsc-compiled upstream JS via Node "
                f"{node_out.get('nodeVersion', 'unknown')} "
                f"(sha256={entry_sha[:16]}); sandbox-exec never invoked"
            ),
        ),
    ]
    if base_sha is not None:
        provenance.append(
            SourceProvenance(
                file=".build/gemini-cli/sandbox/macos/baseProfile.js",
                symbol="BASE_SEATBELT_PROFILE / NETWORK_SEATBELT_PROFILE",
                note=f"Loaded verbatim by compiled upstream JS (sha256={base_sha[:16]})",
            )
        )

    seatbelt_ts = (
        gemini_root
        / "packages"
        / "core"
        / "src"
        / "sandbox"
        / "macos"
        / "seatbeltArgsBuilder.ts"
    )
    if seatbelt_ts.is_file():
        provenance.extend(verify_gemini_seatbelt_source(seatbelt_ts))

    return TargetExtractionResult(
        target="gemini-cli",
        commit_sha=commit_sha,
        backend="sbpl",
        extraction_method="node-compiled-upstream-invocation",
        raw_artifact=profile_text,
        sbpl=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "real_upstream_node",
            "upstream_entrypoint": "targets/.build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js",
            "upstream_build_sha256": entry_sha,
            "upstream_base_profile_sha256": base_sha,
            "node_version": node_out.get("nodeVersion"),
            "stubbed_non_sandbox_imports": list(node_out.get("stubbedImports", [])),
            "node_diagnostics_count": len(node_out.get("diagnostics", [])),
            "workspace_original": ws_orig,
            "workspace_resolved": ws_resolved,
            "tmpdir": tmp_path,
            "workspace_write": config.workspace_write,
            "network_access": config.network_access,
        },
    )


def _extract_gemini_cli_macos_mirror(
    config: GeminiCLIConfig,
    *,
    gemini_root: Path,
    commit_sha: str,
) -> TargetExtractionResult:
    base_profile_ts = (
        gemini_root / "packages" / "core" / "src" / "sandbox" / "macos" / "baseProfile.ts"
    )
    seatbelt_ts = (
        gemini_root
        / "packages"
        / "core"
        / "src"
        / "sandbox"
        / "macos"
        / "seatbeltArgsBuilder.ts"
    )

    base_profile, network_profile = load_gemini_base_profiles(base_profile_ts)
    provenance = verify_gemini_seatbelt_source(seatbelt_ts)

    ws_orig = config.workspace
    ws_resolved = (
        config.workspace_resolved
        if config.workspace_resolved is not None
        else _resolve_to_real_path(ws_orig)
    )

    out: list[str] = [base_profile + "\n"]
    out.append(f'(allow file-read* (subpath "{_escape_scheme_string(ws_orig)}"))\n')
    out.append(f'(allow file-read* (subpath "{_escape_scheme_string(ws_resolved)}"))\n')
    if config.workspace_write:
        out.append(f'(allow file-write* (subpath "{_escape_scheme_string(ws_orig)}"))\n')
        out.append(f'(allow file-write* (subpath "{_escape_scheme_string(ws_resolved)}"))\n')

    tmp_path = _resolve_to_real_path(config.tmpdir or tempfile.gettempdir())
    out.append(f'(allow file-read* file-write* (subpath "{_escape_scheme_string(tmp_path)}"))\n')

    if config.worktree_git_dir:
        out.append(f'(allow file-read* (subpath "{_escape_scheme_string(config.worktree_git_dir)}"))\n')
    if config.main_git_dir:
        out.append(f'(allow file-read* (subpath "{_escape_scheme_string(config.main_git_dir)}"))\n')

    if config.node_root_path is not None:
        out.append(
            f'(allow file-read* (subpath "{_escape_scheme_string(_resolve_to_real_path(config.node_root_path))}"))\n'
        )

    if config.include_host_env_paths:
        path_val = config.env_path if config.env_path is not None else os.environ.get("PATH", "")
        added: set[str] = set()
        for entry in path_val.split(":"):
            if not entry.strip():
                continue
            resolved = _resolve_to_real_path(entry)
            if resolved.endswith("/bin"):
                resolved = posixpath.dirname(resolved)
            if resolved not in added:
                added.add(resolved)
                out.append(f'(allow file-read* (subpath "{_escape_scheme_string(resolved)}"))\n')

    # policyAllowed + globalIncludes
    for allowed_path in [*config.policy_allowed, *config.global_includes]:
        out.append(
            f'(allow file-read* file-write* (subpath "{_escape_scheme_string(allowed_path)}"))\n'
        )

    # GOVERNANCE_FILES
    def deny_unless_explicitly_allowed(
        target_path: str,
        rule_type: str,
        implicitly_allowed: bool = False,
    ) -> str:
        if implicitly_allowed:
            return ""
        real_path = _resolve_to_real_path(target_path)
        if _is_path_explicitly_allowed(target_path, real_path, config.policy_write):
            return ""
        rules = f'(deny file-write* ({rule_type} "{_escape_scheme_string(target_path)}"))\n'
        if real_path != target_path:
            rules += f'(deny file-write* ({rule_type} "{_escape_scheme_string(real_path)}"))\n'
        return rules

    for gov_name, default_is_dir in GOVERNANCE_FILES:
        gov_path = posixpath.join(ws_resolved, gov_name)
        real_gov = _resolve_to_real_path(gov_path)
        is_dir = default_is_dir
        try:
            if os.path.exists(real_gov) or os.path.islink(real_gov):
                is_dir = os.path.isdir(real_gov) and not os.path.islink(real_gov)
        except OSError:
            pass
        out.append(
            deny_unless_explicitly_allowed(
                gov_path,
                "subpath" if is_dir else "literal",
                implicitly_allowed=(config.workspace_write and gov_name != ".git"),
            )
        )

    if config.worktree_git_dir:
        out.append(deny_unless_explicitly_allowed(config.worktree_git_dir, "subpath"))
    if config.main_git_dir:
        out.append(deny_unless_explicitly_allowed(config.main_git_dir, "subpath"))

    # SECRET_FILES regex denies
    search_paths = [
        ws_resolved,
        ws_orig,
        *config.policy_allowed,
        *config.global_includes,
    ]
    for base_path in search_paths:
        escaped_base = _escape_sbpl_regex(base_path)
        for pattern in SECRET_FILES:
            if pattern.endswith("*"):
                base_pat = pattern[:-1].replace(".", "\\\\.")
                regex_pattern = f"^{escaped_base}/(.*/)?{base_pat}[^/]+$"
            else:
                base_pat = pattern.replace(".", "\\\\.")
                regex_pattern = f"^{escaped_base}/(.*/)?{base_pat}$"
            out.append(f'(deny file-read* file-write* (regex #"{regex_pattern}"))\n')

    # policyRead (emitted AFTER SECRET_FILES!)
    for p in config.policy_read:
        is_file = False
        try:
            is_file = os.path.isfile(p)
        except OSError:
            pass
        flt = "literal" if is_file else "subpath"
        out.append(f'(allow file-read* ({flt} "{_escape_scheme_string(p)}"))\n')

    # policyWrite (emitted AFTER SECRET_FILES!)
    for p in config.policy_write:
        is_file = False
        try:
            is_file = os.path.isfile(p)
        except OSError:
            pass
        flt = "literal" if is_file else "subpath"
        out.append(f'(allow file-read* file-write* ({flt} "{_escape_scheme_string(p)}"))\n')

    # forbidden
    for p in config.forbidden:
        out.append(f'(deny file-read* file-write* (subpath "{_escape_scheme_string(p)}"))\n')

    if config.network_access:
        out.append(network_profile)

    profile_text = "".join(out)
    parsed = parse_sbpl(profile_text)

    return TargetExtractionResult(
        target="gemini-cli",
        commit_sha=commit_sha,
        backend="sbpl",
        extraction_method="source-grounded-compiler-extractor",
        raw_artifact=profile_text,
        sbpl=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "python_mirror",
            "upstream_entrypoint": "packages/core/src/sandbox/macos/seatbeltArgsBuilder.ts",
            "workspace_original": ws_orig,
            "workspace_resolved": ws_resolved,
            "tmpdir": tmp_path,
            "workspace_write": config.workspace_write,
            "network_access": config.network_access,
        },
    )


def extract_gemini_cli_macos(
    config: GeminiCLIConfig,
    *,
    target_dir: str | Path | None = None,
    execution_mode: ExecutionMode = "auto",
    build_dir: str | Path | None = None,
    node_bin: str | None = None,
) -> TargetExtractionResult:
    """Extract a macOS Seatbelt SBPL profile from pinned `gemini-cli`.

    In `execution_mode="auto"` (default), runs the real `tsc`-compiled upstream
    `targets/.build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js` via Node
    whenever present, falling back to the Python mirror only when the compiled
    Node build is absent. Use `execution_mode="real_node"` to require the real
    Node compiler or `execution_mode="mirror"` for differential comparison.
    """
    _validate_execution_mode(execution_mode)
    gemini_root, commit_sha = _resolve_gemini_target(target_dir)

    if execution_mode in ("auto", "real_node"):
        resolved_build = _resolve_gemini_build_dir(
            target_dir=target_dir, build_dir=build_dir
        )
        node_executable = _resolve_node_binary(node_bin)
        if resolved_build is not None and node_executable is not None:
            return _extract_gemini_cli_macos_real_node(
                config,
                gemini_root=gemini_root,
                build_root=resolved_build,
                commit_sha=commit_sha,
                node_executable=node_executable,
            )
        if execution_mode == "real_node":
            if resolved_build is None:
                raise FileNotFoundError(
                    "Pre-compiled upstream gemini-cli Node build not found "
                    "(expected targets/.build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js)"
                )
            raise RuntimeError(
                "Node.js binary not found (required for gemini-cli real_node execution)"
            )

    return _extract_gemini_cli_macos_mirror(
        config,
        gemini_root=gemini_root,
        commit_sha=commit_sha,
    )


def _find_secret_files_maxdepth(root_dir: str, maxdepth: int = BWRAP_SECRET_SCAN_MAXDEPTH) -> list[str]:
    """Mirror `find <dir> -maxdepth 3 ... -prune -o -type f (-name .env -o -name .env.*)`.

    In POSIX `find`, `<root_dir>` is depth 0, direct children are depth 1,
    and `-maxdepth 3` visits up to `<root_dir>/a/b/<file>` (depth 3), omitting
    depth >= 4 (`<root_dir>/a/b/c/.env`).
    """
    if not os.path.isdir(root_dir):
        return []
    found: list[str] = []

    def walk(current: str, depth: int) -> None:
        if depth >= maxdepth:
            return
        try:
            entries = sorted(os.scandir(current), key=lambda e: e.name)
        except OSError:
            return
        for entry in entries:
            try:
                is_dir = entry.is_dir(follow_symlinks=False)
                is_file = entry.is_file(follow_symlinks=False)
            except OSError:
                continue
            if is_dir:
                if entry.name in BWRAP_SECRET_PRUNE_DIRS:
                    continue
                walk(entry.path, depth + 1)
            elif is_file:
                if entry.name == ".env" or entry.name.startswith(".env."):
                    found.append(entry.path)

    walk(root_dir, 0)
    return found


def _extract_gemini_cli_linux_real_node(
    config: GeminiCLIConfig,
    *,
    gemini_root: Path,
    build_root: Path,
    commit_sha: str,
    node_executable: str,
) -> TargetExtractionResult:
    entry_js = build_root / "sandbox" / "linux" / "bwrapArgsBuilder.js"
    if not entry_js.is_file():
        raise FileNotFoundError(f"Compiled upstream bwrapArgsBuilder.js missing: {entry_js}")

    ws_orig = config.workspace
    ws_resolved = (
        config.workspace_resolved
        if config.workspace_resolved is not None
        else _resolve_to_real_path(ws_orig)
    )

    payload: dict[str, Any] = {
        "buildRoot": str(build_root.resolve()),
        "backend": "bwrap",
        "resolvedPaths": _build_node_resolved_paths(config, ws_orig, ws_resolved),
        "workspaceWrite": config.workspace_write,
        "networkAccess": config.network_access,
        "maskFilePath": config.mask_file_path,
        "isReadOnlyCommand": config.is_read_only_command,
    }

    node_out = _invoke_gemini_node_compiler(
        backend="bwrap",
        build_root=build_root,
        node_executable=node_executable,
        payload=payload,
    )
    bwrap_args: list[str] = [str(tok) for tok in node_out["bwrapArgs"]]
    if config.command:
        bwrap_args.append("--")
        bwrap_args.extend(config.command)

    parsed = parse_bwrap_argv(bwrap_args)
    entry_sha = _sha256_file(entry_js)

    provenance: list[SourceProvenance] = [
        SourceProvenance(
            file=".build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js",
            symbol="buildBwrapArgs",
            note=(
                f"Executed unmodified tsc-compiled upstream JS via Node "
                f"{node_out.get('nodeVersion', 'unknown')} "
                f"(sha256={entry_sha[:16]}); bwrap never invoked"
            ),
        ),
    ]
    bwrap_ts = (
        gemini_root
        / "packages"
        / "core"
        / "src"
        / "sandbox"
        / "linux"
        / "bwrapArgsBuilder.ts"
    )
    if bwrap_ts.is_file():
        provenance.extend(verify_gemini_bwrap_source(bwrap_ts))

    widened_policy_allowed: list[dict[str, str]] = []
    for allowed_path in config.policy_allowed:
        if not parsed.mounts_for_dest(allowed_path):
            parent = posixpath.dirname(allowed_path)
            parent_mounts = parsed.mounts_for_dest(parent)
            if parent_mounts:
                widened_policy_allowed.append(
                    {
                        "configured": allowed_path,
                        "widened_parent": parent,
                        "flag": parent_mounts[-1].op,
                    }
                )

    skipped_forbidden = [
        p for p in config.forbidden if not parsed.mounts_for_dest(p)
    ]
    masked_secrets = [
        m.dest
        for m in parsed.mounts
        if m.op == "--bind" and m.src == config.mask_file_path
    ]

    return TargetExtractionResult(
        target="gemini-cli",
        commit_sha=commit_sha,
        backend="bwrap",
        extraction_method="node-compiled-upstream-invocation",
        raw_artifact=list(bwrap_args),
        bwrap=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "real_upstream_node",
            "upstream_entrypoint": "targets/.build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js",
            "upstream_build_sha256": entry_sha,
            "node_version": node_out.get("nodeVersion"),
            "stubbed_non_sandbox_imports": list(node_out.get("stubbedImports", [])),
            "node_diagnostics_count": len(node_out.get("diagnostics", [])),
            "workspace_original": ws_orig,
            "workspace_resolved": ws_resolved,
            "widened_policy_allowed": widened_policy_allowed,
            "skipped_missing_forbidden": skipped_forbidden,
            "masked_secret_files": masked_secrets,
            "secret_scan_maxdepth": BWRAP_SECRET_SCAN_MAXDEPTH,
        },
    )


def _extract_gemini_cli_linux_mirror(
    config: GeminiCLIConfig,
    *,
    gemini_root: Path,
    commit_sha: str,
) -> TargetExtractionResult:
    bwrap_ts = (
        gemini_root
        / "packages"
        / "core"
        / "src"
        / "sandbox"
        / "linux"
        / "bwrapArgsBuilder.ts"
    )
    provenance = verify_gemini_bwrap_source(bwrap_ts)

    ws_orig = config.workspace
    ws_resolved = (
        config.workspace_resolved
        if config.workspace_resolved is not None
        else _resolve_to_real_path(ws_orig)
    )

    bwrap_args: list[str] = [
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
    ]
    if config.network_access:
        bwrap_args.append("--share-net")

    bwrap_args.extend(
        [
            "--ro-bind",
            "/",
            "/",
            "--dev",
            "/dev",
            "--proc",
            "/proc",
            "--tmpfs",
            "/tmp",
        ]
    )

    # Mount tuple: (kind, src_or_none, dest)
    mounts: list[tuple[str, str | None, str]] = []

    bind_flag = "--bind-try" if config.workspace_write else "--ro-bind-try"
    mounts.append((bind_flag, ws_orig, ws_orig))
    if ws_resolved != ws_orig:
        mounts.append((bind_flag, ws_resolved, ws_resolved))

    for inc in config.global_includes:
        mounts.append(("--ro-bind-try", inc, inc))

    widened_policy_allowed: list[dict[str, str]] = []
    for allowed_path in config.policy_allowed:
        if os.path.exists(allowed_path):
            mounts.append(("--bind-try", allowed_path, allowed_path))
        else:
            parent = posixpath.dirname(allowed_path)
            flag = "--ro-bind-try" if config.is_read_only_command else "--bind-try"
            mounts.append((flag, parent, parent))
            widened_policy_allowed.append(
                {"configured": allowed_path, "widened_parent": parent, "flag": flag}
            )

    for p in config.policy_read:
        mounts.append(("--ro-bind-try", p, p))
    for p in config.policy_write:
        mounts.append(("--bind-try", p, p))

    policy_write_keys = {_to_path_key(p) for p in config.policy_write}

    for gov_name, _ in GOVERNANCE_FILES:
        file_path = posixpath.join(ws_orig, gov_name)
        real_path = posixpath.join(ws_resolved, gov_name)
        is_explicit = (
            _to_path_key(file_path) in policy_write_keys
            or _to_path_key(real_path) in policy_write_keys
        )
        is_implicit = config.workspace_write and gov_name != ".git"
        if not is_explicit and not is_implicit:
            mounts.append(("--ro-bind", file_path, file_path))
            if real_path != file_path:
                mounts.append(("--ro-bind", real_path, real_path))

    if config.worktree_git_dir and _to_path_key(config.worktree_git_dir) not in policy_write_keys:
        mounts.append(("--ro-bind-try", config.worktree_git_dir, config.worktree_git_dir))
    if config.main_git_dir and _to_path_key(config.main_git_dir) not in policy_write_keys:
        mounts.append(("--ro-bind-try", config.main_git_dir, config.main_git_dir))

    skipped_forbidden: list[str] = []
    for p in config.forbidden:
        if not os.path.exists(p):
            skipped_forbidden.append(p)
            continue
        if os.path.isdir(p):
            mounts.append(("--tmpfs-ro", None, p))
        else:
            mounts.append(("--ro-bind", "/dev/null", p))

    search_dirs_ordered: list[str] = []
    seen_dirs: set[str] = set()
    for d in [ws_orig, ws_resolved, *config.policy_allowed, *config.global_includes]:
        if d not in seen_dirs:
            seen_dirs.add(d)
            search_dirs_ordered.append(d)

    masked_secrets: list[str] = []
    for d in search_dirs_ordered:
        for secret_file in _find_secret_files_maxdepth(d, BWRAP_SECRET_SCAN_MAXDEPTH):
            # Matches `bwrapArgsBuilder.ts:224`: writable `--bind` with `maskFilePath`!
            mounts.append(("--bind", config.mask_file_path, secret_file))
            masked_secrets.append(secret_file)

    # Matches `bwrapArgsBuilder.ts:244`: sort mounts by destination path length (stable).
    mounts.sort(key=lambda m: len(m[2]))

    for kind, src, dest in mounts:
        if kind == "--tmpfs-ro":
            bwrap_args.extend(["--tmpfs", dest, "--remount-ro", dest])
        else:
            assert src is not None
            bwrap_args.extend([kind, src, dest])

    if config.command:
        bwrap_args.append("--")
        bwrap_args.extend(config.command)

    parsed = parse_bwrap_argv(bwrap_args)

    return TargetExtractionResult(
        target="gemini-cli",
        commit_sha=commit_sha,
        backend="bwrap",
        extraction_method="source-grounded-compiler-extractor",
        raw_artifact=list(bwrap_args),
        bwrap=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "python_mirror",
            "upstream_entrypoint": "packages/core/src/sandbox/linux/bwrapArgsBuilder.ts",
            "workspace_original": ws_orig,
            "workspace_resolved": ws_resolved,
            "widened_policy_allowed": widened_policy_allowed,
            "skipped_missing_forbidden": skipped_forbidden,
            "masked_secret_files": masked_secrets,
            "secret_scan_maxdepth": BWRAP_SECRET_SCAN_MAXDEPTH,
        },
    )


def extract_gemini_cli_linux(
    config: GeminiCLIConfig,
    *,
    target_dir: str | Path | None = None,
    execution_mode: ExecutionMode = "auto",
    build_dir: str | Path | None = None,
    node_bin: str | None = None,
) -> TargetExtractionResult:
    """Extract a Linux `bwrap` argv from pinned `gemini-cli`.

    In `execution_mode="auto"` (default), runs the real `tsc`-compiled upstream
    `targets/.build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js` via Node
    whenever present, falling back to the Python mirror only when the compiled
    Node build is absent. Use `execution_mode="real_node"` to require the real
    Node compiler or `execution_mode="mirror"` for differential comparison.
    """
    _validate_execution_mode(execution_mode)
    gemini_root, commit_sha = _resolve_gemini_target(target_dir)

    if execution_mode in ("auto", "real_node"):
        resolved_build = _resolve_gemini_build_dir(
            target_dir=target_dir, build_dir=build_dir
        )
        node_executable = _resolve_node_binary(node_bin)
        if resolved_build is not None and node_executable is not None:
            return _extract_gemini_cli_linux_real_node(
                config,
                gemini_root=gemini_root,
                build_root=resolved_build,
                commit_sha=commit_sha,
                node_executable=node_executable,
            )
        if execution_mode == "real_node":
            if resolved_build is None:
                raise FileNotFoundError(
                    "Pre-compiled upstream gemini-cli Node build not found "
                    "(expected targets/.build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js)"
                )
            raise RuntimeError(
                "Node.js binary not found (required for gemini-cli real_node execution)"
            )

    return _extract_gemini_cli_linux_mirror(
        config,
        gemini_root=gemini_root,
        commit_sha=commit_sha,
    )


def differential_check_gemini_cli(
    config: GeminiCLIConfig,
    *,
    backend: Literal["sbpl", "bwrap"],
    target_dir: str | Path | None = None,
    build_dir: str | Path | None = None,
    node_bin: str | None = None,
) -> dict[str, Any]:
    """Compare real compiled upstream Node output against the Python mirror.

    Returns a structured report detailing both executions, semantic defect
    agreement, and every exact textual/structural difference between real
    upstream output and the Stage-1 Python mirror.
    """
    if backend == "sbpl":
        real = extract_gemini_cli_macos(
            config,
            target_dir=target_dir,
            execution_mode="real_node",
            build_dir=build_dir,
            node_bin=node_bin,
        )
        mirror = extract_gemini_cli_macos(
            config,
            target_dir=target_dir,
            execution_mode="mirror",
        )
        assert real.sbpl is not None and mirror.sbpl is not None
        real_lines = [l for l in str(real.raw_artifact).splitlines() if l.strip()]
        mirror_lines = [l for l in str(mirror.raw_artifact).splitlines() if l.strip()]
        real_set = set(real_lines)
        mirror_set = set(mirror_lines)

        def _env_regexes(res: TargetExtractionResult) -> list[str]:
            assert res.sbpl is not None
            return [
                f.value
                for r in res.sbpl.rules
                if r.action == "deny" and "file-read*" in r.operations
                for f in r.all_filters()
                if f.kind == "regex" and f.is_regex_literal and ".env" in (f.value or "")
            ]

        return {
            "backend": "sbpl",
            "real_execution_mode": real.metadata["compiler_execution_mode"],
            "mirror_execution_mode": mirror.metadata["compiler_execution_mode"],
            "exact_text_match": real.raw_artifact == mirror.raw_artifact,
            "real_rule_count": len(real.sbpl.rules),
            "mirror_rule_count": len(mirror.sbpl.rules),
            "only_in_real_lines": sorted(real_set - mirror_set),
            "only_in_mirror_lines": sorted(mirror_set - real_set),
            "real_env_regexes": _env_regexes(real),
            "mirror_env_regexes": _env_regexes(mirror),
            "env_regexes_identical": _env_regexes(real) == _env_regexes(mirror),
            "real_unlink_denies": len(real.sbpl.rules_for_operation("file-write-unlink", action="deny")),
            "mirror_unlink_denies": len(mirror.sbpl.rules_for_operation("file-write-unlink", action="deny")),
        }

    if backend == "bwrap":
        real = extract_gemini_cli_linux(
            config,
            target_dir=target_dir,
            execution_mode="real_node",
            build_dir=build_dir,
            node_bin=node_bin,
        )
        mirror = extract_gemini_cli_linux(
            config,
            target_dir=target_dir,
            execution_mode="mirror",
        )
        assert real.bwrap is not None and mirror.bwrap is not None
        real_mounts = [(m.op, m.src, m.dest) for m in real.bwrap.mounts]
        mirror_mounts = [(m.op, m.src, m.dest) for m in mirror.bwrap.mounts]
        return {
            "backend": "bwrap",
            "real_execution_mode": real.metadata["compiler_execution_mode"],
            "mirror_execution_mode": mirror.metadata["compiler_execution_mode"],
            "exact_argv_match": real.raw_artifact == mirror.raw_artifact,
            "flags_match": real.bwrap.flags == mirror.bwrap.flags,
            "mount_multiset_match": sorted(real_mounts) == sorted(mirror_mounts),
            "mount_order_match": real_mounts == mirror_mounts,
            "only_in_real_mounts": sorted(set(real_mounts) - set(mirror_mounts)),
            "only_in_mirror_mounts": sorted(set(mirror_mounts) - set(real_mounts)),
            "real_masked_secrets": sorted(real.metadata["masked_secret_files"]),
            "mirror_masked_secrets": sorted(mirror.metadata["masked_secret_files"]),
            "real_skipped_forbidden": list(real.metadata["skipped_missing_forbidden"]),
            "mirror_skipped_forbidden": list(mirror.metadata["skipped_missing_forbidden"]),
        }

    raise ValueError(f"Unsupported backend for differential check: {backend!r}")
