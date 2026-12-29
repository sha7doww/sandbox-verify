"""OpenAI `codex` macOS Seatbelt and Linux Bubblewrap policy extractor.

Supports two execution modes:
- `"real_rust"` / `"auto"` (default when a host-compatible compiled Rust driver
  exists at `targets/.build/bin/codex-dump` or `SANDBOX_VERIFY_CODEX_DUMP_BIN`):
  executes the unmodified upstream Rust policy compilers (`codex-protocol` +
  verbatim `.sbpl` templates / `seatbelt.rs`, and `linux-sandbox/src/{bwrap,mounts}.rs`)
  via `codex-dump` over deterministic stdin/stdout JSON without ever invoking
  `/usr/bin/sandbox-exec` or `bwrap`.
- `"mirror"` (and `"auto"` fallback when `codex-dump` is absent or built for a
  different host OS, such as a Linux ARM64 ELF on Darwin): executes the
  source-grounded Python compiler mirror pinned to `targets/codex`.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable
from dataclasses import dataclass, field
import fnmatch
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import posixpath
import re
import subprocess
from typing import Any, Literal

from sandbox_verify.extractors.ast_types import (
    SourceProvenance,
    TargetExtractionResult,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl

DEFAULT_CODEX_COMMIT = "ad29dc197acc3e38c27f01969b6826214825e188"

ExecutionMode = Literal["auto", "real_rust", "mirror"]
_VALID_EXECUTION_MODES: frozenset[str] = frozenset({"auto", "real_rust", "mirror"})
CodexDumpRunner = Callable[[str], str]

_CODEX_DUMP_ENV = "SANDBOX_VERIFY_CODEX_DUMP_BIN"
_ELF_MAGIC = b"\x7fELF"
_MACHO_MAGICS: frozenset[bytes] = frozenset(
    {
        b"\xfe\xed\xfa\xce",  # Mach-O 32-bit BE
        b"\xce\xfa\xed\xfe",  # Mach-O 32-bit LE
        b"\xfe\xed\xfa\xcf",  # Mach-O 64-bit BE
        b"\xcf\xfa\xed\xfe",  # Mach-O 64-bit LE
        b"\xca\xfe\xba\xbe",  # Universal / Fat Mach-O BE
        b"\xbe\xba\xfe\xca",  # Universal / Fat Mach-O LE
        b"\xca\xfe\xba\xbf",  # Universal / Fat 64-bit Mach-O
    }
)

# Matches `PROTECTED_METADATA_PATH_NAMES` in `codex-rs/protocol/src/permissions.rs:63-90`
PROTECTED_METADATA_PATH_NAMES: tuple[str, ...] = (".git", ".agents", ".codex", ".aws")

# Matches `LINUX_PLATFORM_DEFAULT_READ_ROOTS` in `codex-rs/linux-sandbox/src/bwrap.rs:51-60`
LINUX_PLATFORM_DEFAULT_READ_ROOTS: tuple[str, ...] = (
    "/bin",
    "/sbin",
    "/usr",
    "/etc",
    "/lib",
    "/lib64",
    "/nix/store",
    "/run/current-system/sw",
)

MACOS_SEATBELT_TLS_TRUST_POLICY = (
    '(allow mach-lookup (global-name "com.apple.TrustEvaluationAgent"))\n'
)


def _locate_manifest() -> tuple[Path, dict[str, Any]]:
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets-manifest.json"
        if candidate.is_file():
            return candidate, json.loads(candidate.read_text(encoding="utf-8"))
    return Path("targets-manifest.json"), {}


def _resolve_targets_root(
    manifest: dict[str, Any],
    *,
    targets_root: str | Path | None = None,
    target_dir: str | Path | None = None,
) -> Path:
    if targets_root is not None:
        return Path(targets_root)
    if target_dir is not None:
        return Path(target_dir).parent
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        return Path(env_root)
    raw_root = manifest.get("targets_root")
    if raw_root and not str(raw_root).startswith("${"):
        candidate = Path(raw_root)
        if candidate.exists():
            return candidate
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets"
        if candidate.is_dir():
            return candidate
    return Path("targets")


def _resolve_codex_target(
    target_dir: str | Path | None = None,
    *,
    targets_root: str | Path | None = None,
) -> tuple[Path, str]:
    _, manifest = _locate_manifest()
    repo_meta = manifest.get("repos", {}).get("codex", {})
    commit_sha = str(repo_meta.get("commit", DEFAULT_CODEX_COMMIT))
    if target_dir is not None:
        return Path(target_dir), commit_sha
    return _resolve_targets_root(manifest, targets_root=targets_root) / "codex", commit_sha


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _validate_execution_mode(execution_mode: str) -> None:
    if execution_mode not in _VALID_EXECUTION_MODES:
        raise ValueError(
            f"Unsupported execution_mode {execution_mode!r}; "
            f"expected one of {sorted(_VALID_EXECUTION_MODES)}"
        )


def _check_host_binary_compatibility(
    path: Path, *, host_system: str | None = None
) -> tuple[bool, str, str]:
    """Verify executable bit and ELF/Mach-O magic compatibility with `host_system`."""
    host = host_system or platform.system()
    if not path.is_file():
        return False, "missing", "binary_not_found"
    if not os.access(path, os.X_OK):
        return False, "not_executable", "binary_not_executable"
    try:
        with path.open("rb") as fh:
            magic = fh.read(4)
    except OSError:
        return False, "unreadable", "binary_unreadable"

    if magic.startswith(_ELF_MAGIC):
        if host == "Linux":
            return True, "elf", "compatible_linux_elf"
        if host == "Darwin":
            return False, "elf", "linux_elf_on_darwin_fallback"
        return False, "elf", f"linux_elf_on_{host.lower()}_fallback"

    if magic in _MACHO_MAGICS:
        if host == "Darwin":
            return True, "macho", "compatible_darwin_macho"
        return False, "macho", f"darwin_macho_on_{host.lower()}_fallback"

    if magic.startswith(b"#!"):
        if host in ("Linux", "Darwin"):
            return True, "script", "compatible_posix_script"
        return False, "script", f"posix_script_on_{host.lower()}_fallback"

    return False, "unknown", "unrecognized_binary_magic"


def probe_codex_dump_binary(
    targets_root: str | Path | None = None,
    *,
    target_dir: str | Path | None = None,
    binary_path: str | Path | None = None,
    host_system: str | None = None,
) -> dict[str, Any]:
    """Inspect candidate `codex-dump` binary, SHA-256, and host OS compatibility."""
    if binary_path is not None:
        candidate = Path(binary_path)
        source = "explicit_arg"
    elif os.environ.get(_CODEX_DUMP_ENV):
        candidate = Path(os.environ[_CODEX_DUMP_ENV])
        source = "env"
    else:
        _, manifest = _locate_manifest()
        root = _resolve_targets_root(
            manifest, targets_root=targets_root, target_dir=target_dir
        )
        candidate = root / ".build" / "bin" / "codex-dump"
        source = "targets_build"

    exists = candidate.is_file()
    executable = exists and os.access(candidate, os.X_OK)
    sha256 = _sha256_file(candidate) if exists else None
    compatible, binary_format, reason = _check_host_binary_compatibility(
        candidate, host_system=host_system
    )
    return {
        "driver": "codex-dump",
        "source": source,
        "candidate_path": candidate,
        "exists": exists,
        "executable": executable,
        "binary_format": binary_format,
        "host_system": host_system or platform.system(),
        "compatible": compatible,
        "reason": reason,
        "sha256": sha256,
    }


def find_codex_dump_binary(
    targets_root: str | Path | None = None,
    *,
    target_dir: str | Path | None = None,
    binary_path: str | Path | None = None,
    host_system: str | None = None,
) -> Path | None:
    """Locate a host-compatible executable `codex-dump` binary, or return `None`."""
    info = probe_codex_dump_binary(
        targets_root=targets_root,
        target_dir=target_dir,
        binary_path=binary_path,
        host_system=host_system,
    )
    return info["candidate_path"] if info["compatible"] else None


def _find_line(lines: list[str], needle: str, label: str) -> int:
    for idx, line in enumerate(lines, start=1):
        if needle in line:
            return idx
    raise AssertionError(f"Expected structural anchor {needle!r} not found in {label}")


def _regex_lite_escape(text: str) -> str:
    """Match Rust `regex_lite::escape` (escapes regex metacharacters only, not `/`)."""
    special = set(r"\.+*?()|[]{}^$-#&~")
    out: list[str] = []
    for ch in text:
        if ch in special:
            out.append("\\")
        out.append(ch)
    return "".join(out)


def _is_literal_basename(name: str) -> bool:
    if name in ("", ".", ".."):
        return False
    return not any(ch in name for ch in ("/", "*", "?", "[", "]", "{", "}", "\\"))


def seatbelt_regex_for_glob(pattern: str, *, subtree: bool) -> str | None:
    """Exact port of `seatbelt_regex_for_glob` (`codex-rs/sandboxing/src/seatbelt.rs:586-640`)."""
    if not pattern:
        return None

    regex_parts: list[str] = ["^"]
    chars: deque[str] = deque(pattern)
    saw_glob = False
    alternate_depth = 0

    while chars:
        ch = chars.popleft()
        if ch == "*":
            saw_glob = True
            if chars and chars[0] == "*":
                chars.popleft()
                if chars and chars[0] == "/":
                    chars.popleft()
                    regex_parts.append("(.*/)?")
                else:
                    regex_parts.append(".*")
            else:
                regex_parts.append("[^/]*")
        elif ch == "?":
            saw_glob = True
            regex_parts.append("[^/]")
        elif ch == "\\":
            if chars:
                regex_parts.append(_regex_lite_escape(chars.popleft()))
            else:
                regex_parts.append("\\\\")
        elif ch == "{":
            saw_glob = True
            alternate_depth += 1
            regex_parts.append("(")
        elif ch == "}" and alternate_depth > 0:
            alternate_depth -= 1
            regex_parts.append(")")
        elif ch == "," and alternate_depth > 0:
            regex_parts.append("|")
        elif ch == "[":
            saw_glob = True
            cls_chars: list[str] = []
            closed = False
            while chars:
                c = chars.popleft()
                if c == "]":
                    closed = True
                    break
                cls_chars.append(c)
            if not closed:
                regex_parts.append("\\[")
                for c in reversed(cls_chars):
                    chars.appendleft(c)
                continue
            regex_parts.append("[")
            if cls_chars:
                first = cls_chars[0]
                if first == "!":
                    regex_parts.append("^")
                elif first == "^":
                    regex_parts.append("\\^")
                else:
                    regex_parts.append(first)
                for c in cls_chars[1:]:
                    if c == "\\":
                        regex_parts.append("\\\\")
                    else:
                        regex_parts.append(c)
            regex_parts.append("]")
        elif ch == "]":
            saw_glob = True
            regex_parts.append("\\]")
        else:
            regex_parts.append(_regex_lite_escape(ch))

    # Mirrors `seatbelt.rs:627-629`: close partial brace groups split by Path::ancestors().
    for _ in range(alternate_depth):
        regex_parts.append(")")

    if subtree and (
        not saw_glob or _is_literal_basename(pattern.rsplit("/", 1)[-1])
    ):
        regex_parts.append("(/.*)?")
    regex_parts.append("$")
    return "".join(regex_parts)


def _canonicalize_glob_static_prefix(pattern: str) -> str | None:
    """Mirror `canonicalize_glob_static_prefix_for_sandbox` (`seatbelt.rs:559-578`)."""
    first_glob_idx: int | None = None
    for idx, ch in enumerate(pattern):
        if ch in ("*", "?", "[", "]", "{", "\\"):
            first_glob_idx = idx
            break
    if first_glob_idx is None:
        if os.path.isabs(pattern) and os.path.exists(pattern):
            resolved = os.path.realpath(pattern)
            return resolved if resolved != pattern else None
        return None

    static_prefix = pattern[:first_glob_idx]
    if static_prefix.endswith("/"):
        prefix_end = len(static_prefix) - 1
    else:
        pos = static_prefix.rfind("/")
        prefix_end = pos if pos != -1 else 0
    if prefix_end == 0:
        return None

    prefix = pattern[:prefix_end]
    if not os.path.isabs(prefix) or not os.path.exists(prefix):
        return None
    root = os.path.realpath(prefix)
    normalized = f"{root}{pattern[prefix_end:]}"
    return normalized if normalized != pattern else None


def _rust_path_ancestors_skip_1(pattern: str) -> list[str]:
    """Match Rust `Path::new(pattern).ancestors().skip(1)` lexically on POSIX paths."""
    return [str(p) for p in PurePosixPath(pattern).parents]


def build_seatbelt_unreadable_glob_policy(
    unreadable_globs: list[str],
) -> tuple[str, list[dict[str, Any]]]:
    """Exact port of `build_seatbelt_unreadable_glob_policy` (`seatbelt.rs:522-557`).

    Returns `(sbpl_fragment, ancestor_analysis)` where `ancestor_analysis` records
    each pattern's lexical `Path::ancestors().skip(1)` entries and compiled regexes.
    """
    if not unreadable_globs:
        return "", []

    components: list[str] = []
    analysis: list[dict[str, Any]] = []

    for orig_pattern in unreadable_globs:
        patterns: list[str] = [orig_pattern]
        canon = _canonicalize_glob_static_prefix(orig_pattern)
        if canon is not None and canon not in patterns:
            patterns.append(canon)
        patterns.sort()

        for pat in patterns:
            global_literal = pat.startswith("/**/") and _is_literal_basename(pat[4:])
            main_regex = seatbelt_regex_for_glob(pat, subtree=True)
            if main_regex is None:
                continue
            escaped_main = main_regex.replace('"', '\\"')
            components.append(f'(deny file-read* (regex #"{escaped_main}"))')
            components.append(f'(deny file-write* (regex #"{escaped_main}"))')

            ancestor_records: list[dict[str, str]] = []
            if not global_literal:
                for anc in _rust_path_ancestors_skip_1(pat):
                    anc_regex = seatbelt_regex_for_glob(anc, subtree=False)
                    if anc_regex is None:
                        continue
                    escaped_anc = anc_regex.replace('"', '\\"')
                    components.append(
                        f'(deny file-write-unlink (require-all (vnode-type DIRECTORY) (regex #"{escaped_anc}")))'
                    )
                    ancestor_records.append(
                        {"lexical_ancestor": anc, "compiled_regex": anc_regex}
                    )
            analysis.append(
                {
                    "pattern": pat,
                    "main_regex": main_regex,
                    "global_literal_basename": global_literal,
                    "ancestors": ancestor_records,
                }
            )

    return "\n".join(components), analysis


def _protected_metadata_name_regex(root: str, name: str) -> str:
    """Mirror `seatbelt_protected_metadata_name_regex` (`seatbelt.rs:509-520`)."""
    trimmed = root
    while len(trimmed) > 1 and trimmed.endswith("/"):
        trimmed = trimmed[:-1]
    esc_root = _regex_lite_escape(trimmed)
    esc_name = _regex_lite_escape(name)
    if trimmed == "/":
        return f"^/{esc_name}(/.*)?$"
    return f"^{esc_root}/{esc_name}(/.*)?$"


def _verify_codex_seatbelt_source(seatbelt_rs: Path) -> list[SourceProvenance]:
    lines = seatbelt_rs.read_text(encoding="utf-8").splitlines()
    rel = "codex-rs/sandboxing/src/seatbelt.rs"

    access_line = _find_line(lines, "fn build_seatbelt_access_policy(", rel)
    glob_line = _find_line(lines, "fn build_seatbelt_unreadable_glob_policy(", rel)
    ancestors_line = _find_line(lines, "for ancestor in Path::new(&pattern).ancestors().skip(1)", rel)
    close_brace_line = _find_line(lines, "for _ in 0..alternate_depth {", rel)
    fcntl_line = _find_line(lines, '(deny system-fcntl (fcntl-command 80 110))', rel)

    return [
        SourceProvenance(
            file="codex-rs/sandboxing/src/seatbelt_base_policy.sbpl",
            start_line=1,
            end_line=116,
            symbol="MACOS_SEATBELT_BASE_POLICY",
            note="Real base .sbpl file loaded from pinned targets/codex",
        ),
        SourceProvenance(
            file=rel,
            start_line=access_line,
            end_line=access_line + 85,
            symbol="build_seatbelt_access_policy",
            note="Emits (param \"WRITABLE_ROOT_i\") grants, root-anchor unlink denies, and (require-not ...) carveouts",
        ),
        SourceProvenance(
            file=rel,
            start_line=glob_line,
            end_line=close_brace_line + 12,
            symbol="build_seatbelt_unreadable_glob_policy / seatbelt_regex_for_glob",
            note=f"Lexical Path::ancestors() split (L{ancestors_line}) with partial brace closure (L{close_brace_line})",
        ),
        SourceProvenance(
            file=rel,
            start_line=fcntl_line - 3,
            end_line=fcntl_line + 1,
            symbol="create_seatbelt_command_args_with_profile (system-fcntl)",
            note="Explicitly denies F_MAKECOMPRESSED (80) and F_TRANSFEREXTENTS (110)",
        ),
    ]


def _verify_codex_bwrap_sources(
    linux_bwrap_rs: Path, sandboxing_bwrap_rs: Path, mounts_rs: Path
) -> list[SourceProvenance]:
    linux_lines = linux_bwrap_rs.read_text(encoding="utf-8").splitlines()
    sbx_lines = sandboxing_bwrap_rs.read_text(encoding="utf-8").splitlines()
    mounts_lines = mounts_rs.read_text(encoding="utf-8").splitlines()

    rel_linux = "codex-rs/linux-sandbox/src/bwrap.rs"
    rel_sbx = "codex-rs/sandboxing/src/bwrap.rs"
    rel_mounts = "codex-rs/linux-sandbox/src/mounts.rs"

    create_cmd_line = _find_line(linux_lines, "pub(crate) fn create_bwrap_command_args(", rel_linux)
    create_fs_line = _find_line(linux_lines, "pub(crate) fn create_filesystem_plan(", rel_linux)
    split_glob_line = _find_line(linux_lines, "fn split_glob_pattern(", rel_linux)
    split_match_line = _find_line(
        linux_lines,
        "matches!(ch, '*' | '?' | '[' | ']')",
        rel_linux,
    )
    render_line = _find_line(mounts_lines, "pub(crate) fn render_argv(", rel_mounts)
    pre_exec_line = _find_line(sbx_lines, "pub fn find_system_bwrap_in_path(", rel_sbx)

    return [
        SourceProvenance(
            file=rel_linux,
            start_line=create_cmd_line,
            end_line=create_cmd_line + 95,
            symbol="create_bwrap_command_args",
            note="Namespace flags (--new-session, --die-with-parent, --unshare-user/ipc/pid/net, --cap-drop ALL)",
        ),
        SourceProvenance(
            file=rel_linux,
            start_line=create_fs_line,
            end_line=create_fs_line + 120,
            symbol="create_filesystem_plan",
            note="Ordered mount plan: root ro-bind/tmpfs, writable binds, .git/.codex/.agents/.aws ro carveouts, deny masks",
        ),
        SourceProvenance(
            file=rel_linux,
            start_line=split_glob_line,
            end_line=split_match_line + 15,
            symbol="split_glob_pattern",
            note=f"Matches only '*','?','[',']' at L{split_match_line} (omits '{{' unlike seatbelt.rs)",
        ),
        SourceProvenance(
            file=rel_mounts,
            start_line=render_line,
            end_line=render_line + 80,
            symbol="BwrapArgs::render_argv",
            note="Renders --perms/--ro-bind/--bind/--tmpfs/--remount-ro/--ro-bind-data and splices mounts after --die-with-parent",
        ),
        SourceProvenance(
            file=rel_sbx,
            start_line=pre_exec_line,
            end_line=pre_exec_line + 40,
            symbol="find_system_bwrap_in_path",
            note="Pre-sandbox bwrap executable validation skipping policy-writable PATH candidates",
        ),
    ]


@dataclass
class CodexWritableRootConfig:
    """One writable root and its read-only exclusions in a Codex policy."""

    root: str
    read_only_subpaths: list[str] = field(default_factory=list)
    protected_metadata_names: list[str] = field(
        default_factory=lambda: list(PROTECTED_METADATA_PATH_NAMES)
    )
    include_default_metadata_exclusions: bool = True


@dataclass
class CodexPolicyConfig:
    """Declarative filesystem and network sandbox configuration for OpenAI Codex."""

    cwd: str
    writable_roots: list[CodexWritableRootConfig] = field(default_factory=list)
    readable_roots: list[str] = field(default_factory=list)
    unreadable_roots: list[str] = field(default_factory=list)
    unreadable_globs: list[str] = field(default_factory=list)
    has_full_disk_read_access: bool = True
    has_full_disk_write_access: bool = False
    include_platform_defaults: bool = False
    network_enabled: bool = False
    network_mode: str = "isolated"  # "full_access" | "isolated" | "proxy_only"
    mount_proc: bool = True
    inherit_pid_namespace: bool = False
    profile_kind: str = "process"  # "process" | "inherited_terminal" | "fs_helper"
    command: list[str] = field(default_factory=lambda: ["/bin/sh", "-c", "true"])
    glob_scan_max_depth: int | None = None


def build_codex_dump_request(
    config: CodexPolicyConfig,
    *,
    backend: Literal["sbpl", "bwrap"],
) -> dict[str, Any]:
    """Serialize `CodexPolicyConfig` to `codex-dump`'s exact `DumpRequest` JSON schema."""
    if backend not in ("sbpl", "bwrap"):
        raise ValueError(f"Unsupported codex-dump backend: {backend!r}")

    if config.has_full_disk_write_access:
        writable_roots = ["/"]
    else:
        writable_roots = [wr.root for wr in config.writable_roots]

    read_only_subpaths: list[str] = []
    seen_ro: set[str] = set()
    for wr in config.writable_roots:
        for sub in wr.read_only_subpaths:
            if sub not in seen_ro:
                seen_ro.add(sub)
                read_only_subpaths.append(sub)

    if backend == "sbpl":
        network_access = bool(config.network_enabled)
    else:
        network_access = config.network_mode not in ("isolated", "proxy_only")

    return {
        "backend": backend,
        "cwd": config.cwd,
        "writable_roots": writable_roots,
        "unreadable_roots": list(config.unreadable_roots),
        "unreadable_globs": list(config.unreadable_globs),
        "read_only_subpaths": read_only_subpaths,
        "readable_roots": list(config.readable_roots),
        "has_full_disk_read_access": bool(config.has_full_disk_read_access),
        "include_platform_defaults": bool(config.include_platform_defaults),
        "network_access": network_access,
        "glob_scan_max_depth": config.glob_scan_max_depth,
        "mount_proc": bool(config.mount_proc),
        "inherit_pid_namespace": bool(config.inherit_pid_namespace),
        "command": list(config.command),
    }


def _invoke_codex_dump(
    *,
    backend: Literal["sbpl", "bwrap"],
    payload: dict[str, Any],
    binary_path: Path | None,
    runner: CodexDumpRunner | None,
) -> tuple[dict[str, Any], str]:
    """Run `codex-dump` via subprocess or injected runner and parse its JSON response."""
    request_json = json.dumps(payload)
    if runner is not None:
        raw_stdout = runner(request_json)
        if binary_path is not None and binary_path.is_file():
            binary_sha256 = _sha256_file(binary_path)
        else:
            binary_sha256 = hashlib.sha256(b"injected-runner:codex-dump").hexdigest()
    else:
        if binary_path is None:
            raise RuntimeError("codex-dump binary path is required when runner is not injected")
        proc = subprocess.run(
            [str(binary_path)],
            input=request_json,
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Real upstream codex-dump ({backend}) failed with exit code "
                f"{proc.returncode}:\n{proc.stderr}"
            )
        raw_stdout = proc.stdout
        binary_sha256 = _sha256_file(binary_path)

    try:
        data = json.loads(raw_stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"codex-dump ({backend}) returned invalid JSON stdout: {exc}"
        ) from exc

    if not isinstance(data, dict):
        raise RuntimeError(
            f"codex-dump ({backend}) returned non-object JSON payload: {type(data).__name__}"
        )
    if data.get("target") != "codex" or data.get("backend") != backend:
        raise RuntimeError(
            f"Unexpected codex-dump header: target={data.get('target')!r}, "
            f"backend={data.get('backend')!r} (expected 'codex', {backend!r})"
        )
    return data, binary_sha256


def _real_rust_unavailable_error(probe: dict[str, Any]) -> RuntimeError:
    reason = probe["reason"]
    host = probe["host_system"]
    fmt = probe["binary_format"]
    if reason == "linux_elf_on_darwin_fallback":
        return RuntimeError(
            f"Cannot execute codex-dump natively on {host}: discovered binary is a "
            f"Linux ELF executable ({reason}). Run on Linux (e.g. inside Linux VM/container), "
            f"build a native {host} binary, or use execution_mode='auto'/'mirror'."
        )
    return RuntimeError(
        f"Real upstream codex-dump binary unavailable on {host} "
        f"(format={fmt}, reason={reason}). Build targets/.build/bin/codex-dump, "
        f"set {_CODEX_DUMP_ENV}, or use execution_mode='auto'/'mirror'."
    )


def _effective_exclusions_for_root(wr: CodexWritableRootConfig) -> list[str]:
    exclusions: list[str] = []
    seen: set[str] = set()
    candidates = list(wr.read_only_subpaths)
    if wr.include_default_metadata_exclusions:
        for meta in (".git", ".codex", ".agents", ".aws"):
            candidates.append(posixpath.join(wr.root, meta))
    for p in candidates:
        norm = posixpath.normpath(p)
        if norm not in seen:
            seen.add(norm)
            exclusions.append(norm)
    return exclusions


def _extract_codex_macos_real_rust(
    config: CodexPolicyConfig,
    *,
    codex_root: Path,
    commit_sha: str,
    binary_path: Path | None,
    runner: CodexDumpRunner | None,
) -> TargetExtractionResult:
    payload = build_codex_dump_request(config, backend="sbpl")
    resp, binary_sha256 = _invoke_codex_dump(
        backend="sbpl",
        payload=payload,
        binary_path=binary_path,
        runner=runner,
    )
    profile_text = str(resp.get("profile_text", ""))
    if not profile_text.strip():
        raise RuntimeError("codex-dump (sbpl) returned empty profile_text")
    params = {str(k): str(v) for k, v in (resp.get("params") or {}).items()}
    seatbelt_args = [str(tok) for tok in (resp.get("seatbelt_args") or [])]
    compiler_mode = str(resp.get("compiler_mode", "upstream_codex_dump"))

    parsed = parse_sbpl(profile_text, params=params)
    _, glob_analysis = build_seatbelt_unreadable_glob_policy(config.unreadable_globs)

    provenance: list[SourceProvenance] = [
        SourceProvenance(
            file=".build/bin/codex-dump",
            symbol=compiler_mode,
            note=(
                f"Executed unmodified upstream codex-dump Rust binary "
                f"(sha256={binary_sha256[:16]}); sandbox-exec never invoked"
            ),
        )
    ]
    seatbelt_rs = codex_root / "codex-rs" / "sandboxing" / "src" / "seatbelt.rs"
    if seatbelt_rs.is_file():
        provenance.extend(_verify_codex_seatbelt_source(seatbelt_rs))

    return TargetExtractionResult(
        target="codex",
        commit_sha=commit_sha,
        backend="sbpl",
        extraction_method="rust-upstream-binary-invocation",
        raw_artifact=profile_text,
        sbpl=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "real_upstream_rust",
            "upstream_driver": "codex-dump",
            "upstream_compiler_mode": compiler_mode,
            "upstream_binary_sha256": binary_sha256,
            "upstream_runner_injected": runner is not None,
            "params": dict(params),
            "seatbelt_argv": seatbelt_args,
            "unreadable_glob_analysis": glob_analysis,
        },
    )


def _extract_codex_macos_mirror(
    config: CodexPolicyConfig,
    *,
    codex_root: Path,
    commit_sha: str,
    fallback_reason: str | None = None,
    discovered_binary_format: str | None = None,
    discovered_binary_sha256: str | None = None,
) -> TargetExtractionResult:
    sbx_src = codex_root / "codex-rs" / "sandboxing" / "src"

    base_sbpl = (sbx_src / "seatbelt_base_policy.sbpl").read_text(encoding="utf-8")
    net_sbpl = (sbx_src / "seatbelt_network_policy.sbpl").read_text(encoding="utf-8")
    prefs_sbpl = (sbx_src / "seatbelt_preferences_policy.sbpl").read_text(encoding="utf-8")
    defaults_sbpl = (sbx_src / "seatbelt_read_only_platform_defaults.sbpl").read_text(
        encoding="utf-8"
    )
    provenance = _verify_codex_seatbelt_source(sbx_src / "seatbelt.rs")

    params: dict[str, str] = {}
    protected_ancestors: set[str] = set()

    # --- File Read Policy ---
    if config.has_full_disk_read_access:
        if not config.unreadable_roots:
            file_read_rules = "; allow read-only file operations\n(allow file-read*)"
        else:
            params["READABLE_ROOT_0"] = "/"
            parts = ['(subpath (param "READABLE_ROOT_0"))']
            for j, excl in enumerate(config.unreadable_roots):
                pname = f"READABLE_ROOT_0_EXCLUDED_{j}"
                params[pname] = excl
                parts.append(f'(require-not (literal (param "{pname}")))')
                parts.append(f'(require-not (subpath (param "{pname}")))')
            file_read_rules = (
                "; allow read-only file operations\n"
                f"(allow file-read*\n(require-all {' '.join(parts)} )\n)"
            )
    else:
        read_components: list[str] = []
        for idx, root in enumerate(config.readable_roots):
            rparam = f"READABLE_ROOT_{idx}"
            params[rparam] = root
            excls = [
                u for u in config.unreadable_roots if u == root or u.startswith(root.rstrip("/") + "/")
            ]
            if not excls:
                read_components.append(f'(subpath (param "{rparam}"))')
            else:
                parts = [f'(subpath (param "{rparam}"))']
                for j, excl in enumerate(excls):
                    eparam = f"READABLE_ROOT_{idx}_EXCLUDED_{j}"
                    params[eparam] = excl
                    parts.append(f'(require-not (literal (param "{eparam}")))')
                    parts.append(f'(require-not (subpath (param "{eparam}")))')
                read_components.append(f"(require-all {' '.join(parts)} )")
        if read_components:
            file_read_rules = (
                "; allow read-only file operations\n"
                "(allow file-read*\n" + " ".join(read_components) + "\n)"
            )
        else:
            file_read_rules = ""

    # --- File Write Policy ---
    if config.has_full_disk_write_access:
        if not config.unreadable_roots:
            file_write_rules = '(allow file-write* (regex #"^/"))'
        else:
            params["WRITABLE_ROOT_0"] = "/"
            parts = ['(subpath (param "WRITABLE_ROOT_0"))']
            for j, excl in enumerate(config.unreadable_roots):
                eparam = f"WRITABLE_ROOT_0_EXCLUDED_{j}"
                params[eparam] = excl
                parts.append(f'(require-not (literal (param "{eparam}")))')
                parts.append(f'(require-not (subpath (param "{eparam}")))')
            file_write_rules = (
                f"(allow file-write*\n(require-all {' '.join(parts)} )\n)\n"
                '(deny file-write-unlink (require-all (literal (param "WRITABLE_ROOT_0")) (vnode-type DIRECTORY)))'
            )
    else:
        write_components: list[str] = []
        root_anchor_denies: list[str] = []
        for idx, wr in enumerate(config.writable_roots):
            wparam = f"WRITABLE_ROOT_{idx}"
            params[wparam] = wr.root
            root_anchor_denies.append(
                f'(deny file-write-unlink (require-all (literal (param "{wparam}")) (vnode-type DIRECTORY)))'
            )
            exclusions = _effective_exclusions_for_root(wr)
            for u in config.unreadable_roots:
                if (u == wr.root or u.startswith(wr.root.rstrip("/") + "/")) and u not in exclusions:
                    exclusions.append(u)
            for excl in exclusions:
                for anc in _rust_path_ancestors_skip_1(excl):
                    if anc == wr.root or anc.startswith(wr.root.rstrip("/") + "/"):
                        protected_ancestors.add(anc)

            is_file = os.path.isfile(wr.root) and not os.path.islink(wr.root)
            root_filter = (
                f'(literal (param "{wparam}"))' if is_file else f'(subpath (param "{wparam}"))'
            )
            if not exclusions and not wr.protected_metadata_names:
                write_components.append(root_filter)
            else:
                parts = [root_filter]
                for j, excl in enumerate(exclusions):
                    eparam = f"WRITABLE_ROOT_{idx}_EXCLUDED_{j}"
                    params[eparam] = excl
                    parts.append(f'(require-not (literal (param "{eparam}")))')
                    parts.append(f'(require-not (subpath (param "{eparam}")))')
                for meta_name in wr.protected_metadata_names:
                    meta_re = _protected_metadata_name_regex(wr.root, meta_name).replace('"', '\\"')
                    parts.append(f'(require-not (regex #"{meta_re}"))')
                write_components.append(f"(require-all {' '.join(parts)} )")

        if write_components:
            file_write_rules = "\n".join(
                [
                    "(allow file-write*\n" + " ".join(write_components) + "\n)",
                    *root_anchor_denies,
                ]
            )
        else:
            file_write_rules = ""

    # --- Network Policy ---
    network_rules = ""
    if config.network_enabled:
        network_rules = (
            "(allow network-outbound)\n(allow network-inbound)\n"
            + net_sbpl
            + "\n"
            + MACOS_SEATBELT_TLS_TRUST_POLICY
        )

    # --- Unreadable Glob Policy ---
    deny_read_policy, glob_analysis = build_seatbelt_unreadable_glob_policy(
        config.unreadable_globs
    )

    sections: list[str] = [
        base_sbpl,
        file_read_rules,
        file_write_rules,
        network_rules,
    ]
    if config.has_full_disk_read_access:
        sections.append(prefs_sbpl)
    if config.include_platform_defaults:
        sections.append(defaults_sbpl)
    sections.append('(deny mach-lookup (xpc-service-name-prefix ""))')
    if deny_read_policy:
        sections.append(deny_read_policy)

    for idx, anc in enumerate(sorted(protected_ancestors)):
        pname = f"PROTECTED_ANCESTOR_{idx}"
        params[pname] = anc
        sections.append(
            f'(deny file-write-unlink (require-all (vnode-type DIRECTORY) (literal (param "{pname}"))))'
        )

    # Mirrors `seatbelt.rs:993-998`: F_MAKECOMPRESSED = 80, F_TRANSFEREXTENTS = 110.
    if not config.has_full_disk_write_access:
        sections.append("(deny system-fcntl (fcntl-command 80 110))")

    if config.profile_kind == "inherited_terminal":
        # macOS TIOCSTI = 0x80017472 = 2147578994
        sections.append("(deny file-ioctl (ioctl-command 2147578994))")

    full_policy = "\n".join(s for s in sections if s)
    parsed = parse_sbpl(full_policy, params=params)

    seatbelt_args = ["-p", full_policy]
    seatbelt_args.extend(f"-D{k}={v}" for k, v in params.items())
    seatbelt_args.append("--")
    seatbelt_args.extend(config.command)

    metadata: dict[str, Any] = {
        "compiler_execution_mode": "python_mirror",
        "upstream_driver": None,
        "params": dict(params),
        "seatbelt_argv": seatbelt_args,
        "unreadable_glob_analysis": glob_analysis,
    }
    if fallback_reason is not None:
        metadata["fallback_reason"] = fallback_reason
    if discovered_binary_format is not None:
        metadata["discovered_binary_format"] = discovered_binary_format
    if discovered_binary_sha256 is not None:
        metadata["discovered_binary_sha256"] = discovered_binary_sha256

    return TargetExtractionResult(
        target="codex",
        commit_sha=commit_sha,
        backend="sbpl",
        extraction_method="sbpl-file-and-compiler-extractor",
        raw_artifact=full_policy,
        sbpl=parsed,
        provenance=provenance,
        metadata=metadata,
    )


def extract_codex_macos(
    config: CodexPolicyConfig,
    *,
    target_dir: str | Path | None = None,
    targets_root: str | Path | None = None,
    execution_mode: ExecutionMode = "auto",
    binary_path: str | Path | None = None,
    runner: CodexDumpRunner | None = None,
) -> TargetExtractionResult:
    """Extract a macOS Seatbelt SBPL profile + `-D` params from pinned `codex`.

    In `execution_mode="auto"` (default), invokes the real compiled upstream
    `codex-dump` binary whenever a host-compatible executable exists (or when
    `runner` is injected), cleanly falling back to `"python_mirror"` when the
    binary is absent or built for a different host OS (e.g. Linux ELF on Darwin).
    """
    _validate_execution_mode(execution_mode)
    codex_root, commit_sha = _resolve_codex_target(
        target_dir, targets_root=targets_root
    )

    if execution_mode in ("auto", "real_rust"):
        if runner is not None:
            resolved_bin = Path(binary_path) if binary_path is not None else None
            return _extract_codex_macos_real_rust(
                config,
                codex_root=codex_root,
                commit_sha=commit_sha,
                binary_path=resolved_bin,
                runner=runner,
            )

        if config.profile_kind != "process":
            if execution_mode == "real_rust":
                raise RuntimeError(
                    f"codex-dump only supports profile_kind='process' "
                    f"(got {config.profile_kind!r})"
                )
            return _extract_codex_macos_mirror(
                config,
                codex_root=codex_root,
                commit_sha=commit_sha,
                fallback_reason="unsupported_profile_kind_for_codex_dump",
            )

        probe = probe_codex_dump_binary(
            targets_root=targets_root,
            target_dir=target_dir,
            binary_path=binary_path,
        )
        if probe["compatible"]:
            return _extract_codex_macos_real_rust(
                config,
                codex_root=codex_root,
                commit_sha=commit_sha,
                binary_path=probe["candidate_path"],
                runner=None,
            )
        if execution_mode == "real_rust":
            raise _real_rust_unavailable_error(probe)
        return _extract_codex_macos_mirror(
            config,
            codex_root=codex_root,
            commit_sha=commit_sha,
            fallback_reason=probe["reason"],
            discovered_binary_format=probe["binary_format"],
            discovered_binary_sha256=probe["sha256"],
        )

    return _extract_codex_macos_mirror(
        config,
        codex_root=codex_root,
        commit_sha=commit_sha,
    )


extract_codex_seatbelt = extract_codex_macos


def _split_linux_glob_pattern(pattern: str, cwd: str) -> tuple[str, str] | None:
    """Exact port of `split_glob_pattern` (`codex-rs/linux-sandbox/src/bwrap.rs:1640-1666`).

    NOTE: Unlike `seatbelt.rs:561`, `linux-sandbox/src/bwrap.rs:1647` only treats
    `*`, `?`, `[`, `]` as glob metacharacters — omitting `{`!
    """
    abs_pat = pattern if posixpath.isabs(pattern) else posixpath.normpath(posixpath.join(cwd, pattern))
    first_glob_idx: int | None = None
    for idx, ch in enumerate(abs_pat):
        if ch in ("*", "?", "[", "]"):
            first_glob_idx = idx
            break
    if first_glob_idx is None:
        return None
    static_prefix = abs_pat[:first_glob_idx]
    if not static_prefix or static_prefix == "/":
        return None
    if static_prefix.endswith("/"):
        search_root_end = len(static_prefix) - 1
    else:
        pos = static_prefix.rfind("/")
        search_root_end = pos if pos != -1 else 0
    search_root = "/" if search_root_end == 0 else abs_pat[:search_root_end]
    glob_tail = abs_pat[search_root_end + 1 :]
    if not glob_tail:
        return None
    return search_root, glob_tail


def _glob_match_rel(rel_path: str, glob_pattern: str) -> bool:
    """Match a relative path against a git-style glob tail (supports `**/`)."""
    re_pat = seatbelt_regex_for_glob("/" + glob_pattern, subtree=False)
    if re_pat is None:
        return fnmatch.fnmatchcase(rel_path, glob_pattern)
    return re.match(re_pat, "/" + rel_path) is not None


def _expand_linux_unreadable_globs(
    patterns: list[str], cwd: str
) -> tuple[list[str], list[str]]:
    """Expand unreadable globs matching `expand_unreadable_globs` (`bwrap.rs:1584-1638`).

    Returns `(matched_paths, rejected_patterns)` where `rejected_patterns`
    captures patterns that fail `split_glob_pattern` (e.g. brace-only globs).
    """
    matched: set[str] = set()
    rejected: list[str] = []

    for pat in patterns:
        split = _split_linux_glob_pattern(pat, cwd)
        if split is None:
            rejected.append(pat)
            continue
        search_root, glob_tail = split
        if not os.path.isdir(search_root):
            continue
        for dirpath, _dirnames, filenames in os.walk(search_root, followlinks=False):
            for fname in filenames:
                full = posixpath.join(dirpath, fname)
                rel = posixpath.relpath(full, search_root)
                if _glob_match_rel(rel, glob_tail):
                    matched.add(full)
                    if os.path.islink(full):
                        resolved = os.path.realpath(full)
                        if resolved != full:
                            matched.add(resolved)

    return sorted(matched), rejected


def _first_missing_component(path: str) -> str | None:
    parts = [p for p in posixpath.normpath(path).split("/") if p]
    cur = ""
    for part in parts:
        cur = f"{cur}/{part}"
        if not os.path.exists(cur) and not os.path.islink(cur):
            return cur
    return None


def _extract_codex_linux_real_rust(
    config: CodexPolicyConfig,
    *,
    codex_root: Path,
    commit_sha: str,
    binary_path: Path | None,
    runner: CodexDumpRunner | None,
) -> TargetExtractionResult:
    payload = build_codex_dump_request(config, backend="bwrap")
    resp, binary_sha256 = _invoke_codex_dump(
        backend="bwrap",
        payload=payload,
        binary_path=binary_path,
        runner=runner,
    )
    bwrap_argv = [str(tok) for tok in (resp.get("bwrap_argv") or [])]
    if not bwrap_argv:
        raise RuntimeError("codex-dump (bwrap) returned empty bwrap_argv")
    compiler_mode = str(resp.get("compiler_mode", "upstream_linux_sandbox_bwrap_rs"))

    parsed = parse_bwrap_argv(bwrap_argv)
    expanded_globs = [str(p) for p in (resp.get("expanded_unreadable_globs") or [])]
    rejected_globs = [
        p
        for p in config.unreadable_globs
        if _split_linux_glob_pattern(p, config.cwd) is None
    ]

    provenance: list[SourceProvenance] = [
        SourceProvenance(
            file=".build/bin/codex-dump",
            symbol=compiler_mode,
            note=(
                f"Executed unmodified upstream codex-dump Rust binary "
                f"(sha256={binary_sha256[:16]}); bwrap never invoked"
            ),
        )
    ]
    linux_bwrap_rs = codex_root / "codex-rs" / "linux-sandbox" / "src" / "bwrap.rs"
    mounts_rs = codex_root / "codex-rs" / "linux-sandbox" / "src" / "mounts.rs"
    sandboxing_bwrap_rs = codex_root / "codex-rs" / "sandboxing" / "src" / "bwrap.rs"
    if linux_bwrap_rs.is_file() and mounts_rs.is_file() and sandboxing_bwrap_rs.is_file():
        provenance.extend(
            _verify_codex_bwrap_sources(linux_bwrap_rs, sandboxing_bwrap_rs, mounts_rs)
        )

    return TargetExtractionResult(
        target="codex",
        commit_sha=commit_sha,
        backend="bwrap",
        extraction_method="rust-upstream-binary-invocation",
        raw_artifact=list(bwrap_argv),
        bwrap=parsed,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "real_upstream_rust",
            "upstream_driver": "codex-dump",
            "upstream_compiler_mode": compiler_mode,
            "upstream_binary_sha256": binary_sha256,
            "upstream_runner_injected": runner is not None,
            "expanded_unreadable_glob_matches": expanded_globs,
            "rejected_linux_globs": rejected_globs,
            "network_mode": config.network_mode,
            "mount_plan": resp.get("mount_plan"),
        },
    )


def _extract_codex_linux_mirror(
    config: CodexPolicyConfig,
    *,
    codex_root: Path,
    commit_sha: str,
    fallback_reason: str | None = None,
    discovered_binary_format: str | None = None,
    discovered_binary_sha256: str | None = None,
) -> TargetExtractionResult:
    linux_bwrap_rs = codex_root / "codex-rs" / "linux-sandbox" / "src" / "bwrap.rs"
    mounts_rs = codex_root / "codex-rs" / "linux-sandbox" / "src" / "mounts.rs"
    sandboxing_bwrap_rs = codex_root / "codex-rs" / "sandboxing" / "src" / "bwrap.rs"

    provenance = _verify_codex_bwrap_sources(linux_bwrap_rs, sandboxing_bwrap_rs, mounts_rs)

    expanded_glob_matches, rejected_globs = _expand_linux_unreadable_globs(
        config.unreadable_globs, config.cwd
    )
    unreadable_roots = sorted(set([*config.unreadable_roots, *expanded_glob_matches]))

    # Mount argv built separately and spliced right after `--die-with-parent` (`mounts.rs:141-143`).
    mount_argv: list[str] = []
    synthetic_roots: list[str] = []

    if config.has_full_disk_read_access or "/" in config.readable_roots:
        mount_argv.extend(["--ro-bind", "/", "/", "--dev", "/dev"])
    else:
        mount_argv.extend(["--tmpfs", "/", "--dev", "/dev"])
        synthetic_roots.extend(["/dev", "/"])
        read_roots = sorted(set(config.readable_roots))
        if config.include_platform_defaults:
            for default_root in LINUX_PLATFORM_DEFAULT_READ_ROOTS:
                if os.path.exists(default_root) and default_root not in read_roots:
                    read_roots.append(default_root)
        for rr in sorted(set(read_roots)):
            if os.path.exists(rr):
                mount_argv.extend(["--ro-bind", rr, rr])

    writable_paths = [wr.root for wr in config.writable_roots]

    def append_mask_denial(target: str) -> None:
        if os.path.isdir(target):
            has_writable_desc = any(
                w != target and w.startswith(target.rstrip("/") + "/") for w in writable_paths
            )
            mode = "111" if has_writable_desc else "000"
            mount_argv.extend(["--perms", mode, "--tmpfs", target])
            if has_writable_desc:
                for w in sorted(writable_paths, key=lambda p: p.count("/")):
                    if w != target and w.startswith(target.rstrip("/") + "/"):
                        rel = posixpath.relpath(w, target)
                        cur = target
                        for seg in rel.split("/"):
                            cur = posixpath.join(cur, seg)
                            mount_argv.extend(["--dir", cur])
            mount_argv.extend(["--remount-ro", target])
        elif os.path.exists(target):
            # Matches `Op::FileMask` (`mounts.rs:51,115-120`): `--perms 000 --ro-bind-data <fd> <dest>`
            mount_argv.extend(["--perms", "000", "--ro-bind-data", "/dev/null", target])
        else:
            missing = _first_missing_component(target)
            if missing and any(
                missing == w or missing.startswith(w.rstrip("/") + "/") for w in writable_paths
            ):
                if missing == target:
                    mount_argv.extend(["--ro-bind-data", "/dev/null", missing])
                else:
                    mount_argv.extend(
                        ["--perms", "555", "--tmpfs", missing, "--remount-ro", missing]
                    )

    # 1. Mask unreadable ancestors of writable roots first (`bwrap.rs:815-830`).
    unreadable_ancestors = sorted(
        [
            u
            for u in unreadable_roots
            if not any(u == w or u.startswith(w.rstrip("/") + "/") for w in writable_paths)
            and any(w.startswith(u.rstrip("/") + "/") for w in writable_paths)
        ],
        key=lambda p: p.count("/"),
    )
    for anc in unreadable_ancestors:
        append_mask_denial(anc)

    # 2. Layer writable roots + read-only subpaths + nested unreadable masks (`bwrap.rs:835-1065`).
    for wr in sorted(config.writable_roots, key=lambda item: item.root):
        mount_argv.extend(["--bind", wr.root, wr.root])
        exclusions = sorted(_effective_exclusions_for_root(wr), key=lambda p: p.count("/"))
        for sub in exclusions:
            if sub in unreadable_roots:
                continue
            if os.path.exists(sub):
                mount_argv.extend(["--ro-bind", sub, sub])
            else:
                missing = _first_missing_component(sub)
                if missing and (
                    missing == wr.root or missing.startswith(wr.root.rstrip("/") + "/")
                ):
                    if posixpath.basename(missing) in PROTECTED_METADATA_PATH_NAMES:
                        mount_argv.extend(
                            ["--perms", "555", "--tmpfs", missing, "--remount-ro", missing]
                        )
                    else:
                        mount_argv.extend(["--ro-bind-data", "/dev/null", missing])

        for u in unreadable_roots:
            if u == wr.root or u.startswith(wr.root.rstrip("/") + "/"):
                append_mask_denial(u)

    # 3. Mask rootless unreadable paths (`bwrap.rs:1067-1097`).
    for u in sorted(unreadable_roots, key=lambda p: p.count("/")):
        if any(
            u == w or u.startswith(w.rstrip("/") + "/") or w.startswith(u.rstrip("/") + "/")
            for w in writable_paths
        ):
            continue
        append_mask_denial(u)

    if config.mount_proc:
        mount_argv.extend(["--proc", "/proc"])

    for sroot in synthetic_roots:
        mount_argv.extend(["--remount-ro", sroot])

    # Assemble final argv matching `create_bwrap_command_args` + `render_argv` splice point.
    argv: list[str] = [
        "bwrap",
        "--new-session",
        "--die-with-parent",
        *mount_argv,
        "--unshare-user",
        "--unshare-ipc",
    ]
    if not config.inherit_pid_namespace:
        argv.append("--unshare-pid")
    if config.network_mode in ("isolated", "proxy_only"):
        argv.append("--unshare-net")
    argv.extend(["--cap-drop", "ALL", "--", *config.command])

    parsed = parse_bwrap_argv(argv)

    metadata: dict[str, Any] = {
        "compiler_execution_mode": "python_mirror",
        "upstream_driver": None,
        "expanded_unreadable_glob_matches": expanded_glob_matches,
        "rejected_linux_globs": rejected_globs,
        "network_mode": config.network_mode,
    }
    if fallback_reason is not None:
        metadata["fallback_reason"] = fallback_reason
    if discovered_binary_format is not None:
        metadata["discovered_binary_format"] = discovered_binary_format
    if discovered_binary_sha256 is not None:
        metadata["discovered_binary_sha256"] = discovered_binary_sha256

    return TargetExtractionResult(
        target="codex",
        commit_sha=commit_sha,
        backend="bwrap",
        extraction_method="source-grounded-compiler-extractor",
        raw_artifact=list(argv),
        bwrap=parsed,
        provenance=provenance,
        metadata=metadata,
    )


def extract_codex_linux(
    config: CodexPolicyConfig,
    *,
    target_dir: str | Path | None = None,
    targets_root: str | Path | None = None,
    execution_mode: ExecutionMode = "auto",
    binary_path: str | Path | None = None,
    runner: CodexDumpRunner | None = None,
) -> TargetExtractionResult:
    """Extract a Linux `bwrap` argv from pinned `codex`.

    In `execution_mode="auto"` (default), invokes the real compiled upstream
    `codex-dump` binary whenever a host-compatible executable exists (or when
    `runner` is injected), cleanly falling back to `"python_mirror"` when the
    binary is absent or built for a different host OS (e.g. Linux ELF on Darwin).
    """
    _validate_execution_mode(execution_mode)
    codex_root, commit_sha = _resolve_codex_target(
        target_dir, targets_root=targets_root
    )

    if execution_mode in ("auto", "real_rust"):
        if runner is not None:
            resolved_bin = Path(binary_path) if binary_path is not None else None
            return _extract_codex_linux_real_rust(
                config,
                codex_root=codex_root,
                commit_sha=commit_sha,
                binary_path=resolved_bin,
                runner=runner,
            )

        probe = probe_codex_dump_binary(
            targets_root=targets_root,
            target_dir=target_dir,
            binary_path=binary_path,
        )
        if probe["compatible"]:
            return _extract_codex_linux_real_rust(
                config,
                codex_root=codex_root,
                commit_sha=commit_sha,
                binary_path=probe["candidate_path"],
                runner=None,
            )
        if execution_mode == "real_rust":
            raise _real_rust_unavailable_error(probe)
        return _extract_codex_linux_mirror(
            config,
            codex_root=codex_root,
            commit_sha=commit_sha,
            fallback_reason=probe["reason"],
            discovered_binary_format=probe["binary_format"],
            discovered_binary_sha256=probe["sha256"],
        )

    return _extract_codex_linux_mirror(
        config,
        codex_root=codex_root,
        commit_sha=commit_sha,
    )


extract_codex_bwrap = extract_codex_linux


def differential_check_codex(
    config: CodexPolicyConfig,
    *,
    backend: Literal["sbpl", "bwrap"],
    target_dir: str | Path | None = None,
    targets_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    runner: CodexDumpRunner | None = None,
) -> dict[str, Any]:
    """Compare real upstream Rust `codex-dump` output against the Python mirror."""
    if backend == "sbpl":
        real = extract_codex_macos(
            config,
            target_dir=target_dir,
            targets_root=targets_root,
            execution_mode="real_rust",
            binary_path=binary_path,
            runner=runner,
        )
        mirror = extract_codex_macos(
            config,
            target_dir=target_dir,
            targets_root=targets_root,
            execution_mode="mirror",
        )
        assert real.sbpl is not None and mirror.sbpl is not None
        real_lines = [line for line in str(real.raw_artifact).splitlines() if line.strip()]
        mirror_lines = [line for line in str(mirror.raw_artifact).splitlines() if line.strip()]
        real_set = set(real_lines)
        mirror_set = set(mirror_lines)
        real_params = dict(real.metadata.get("params", {}))
        mirror_params = dict(mirror.metadata.get("params", {}))

        def _deny_read_regexes(res: TargetExtractionResult) -> list[str]:
            assert res.sbpl is not None
            return sorted(
                {
                    f.value
                    for r in res.sbpl.rules
                    if r.action == "deny" and "file-read*" in r.operations
                    for f in r.all_filters()
                    if f.kind == "regex" and f.value is not None
                }
            )

        real_regexes = _deny_read_regexes(real)
        mirror_regexes = _deny_read_regexes(mirror)
        real_fcntl = real.sbpl.has_fcntl_deny({80, 110})
        mirror_fcntl = mirror.sbpl.has_fcntl_deny({80, 110})

        return {
            "backend": "sbpl",
            "real_execution_mode": real.metadata["compiler_execution_mode"],
            "mirror_execution_mode": mirror.metadata["compiler_execution_mode"],
            "upstream_driver": real.metadata.get("upstream_driver"),
            "upstream_binary_sha256": real.metadata.get("upstream_binary_sha256"),
            "exact_text_match": real.raw_artifact == mirror.raw_artifact,
            "params_match": real_params == mirror_params,
            "only_in_real_params": {
                k: v for k, v in real_params.items() if mirror_params.get(k) != v
            },
            "only_in_mirror_params": {
                k: v for k, v in mirror_params.items() if real_params.get(k) != v
            },
            "real_rule_count": len(real.sbpl.rules),
            "mirror_rule_count": len(mirror.sbpl.rules),
            "only_in_real_lines": sorted(real_set - mirror_set),
            "only_in_mirror_lines": sorted(mirror_set - real_set),
            "real_fcntl_deny_80_110": real_fcntl,
            "mirror_fcntl_deny_80_110": mirror_fcntl,
            "fcntl_deny_match": real_fcntl == mirror_fcntl,
            "real_unlink_denies": len(
                real.sbpl.rules_for_operation("file-write-unlink", action="deny")
            ),
            "mirror_unlink_denies": len(
                mirror.sbpl.rules_for_operation("file-write-unlink", action="deny")
            ),
            "real_glob_deny_regexes": real_regexes,
            "mirror_glob_deny_regexes": mirror_regexes,
            "glob_deny_regexes_match": real_regexes == mirror_regexes,
        }

    if backend == "bwrap":
        real = extract_codex_linux(
            config,
            target_dir=target_dir,
            targets_root=targets_root,
            execution_mode="real_rust",
            binary_path=binary_path,
            runner=runner,
        )
        mirror = extract_codex_linux(
            config,
            target_dir=target_dir,
            targets_root=targets_root,
            execution_mode="mirror",
        )
        assert real.bwrap is not None and mirror.bwrap is not None
        real_mounts_raw = [(m.op, m.src, m.dest, m.perms) for m in real.bwrap.mounts]
        mirror_mounts_raw = [(m.op, m.src, m.dest, m.perms) for m in mirror.bwrap.mounts]

        def _norm_mount(m: tuple[str, str | None, str, str | None]) -> tuple[str, str | None, str, str | None]:
            op, src, dest, perms = m
            if op in ("--ro-bind-data", "--bind-data"):
                return (op, "<fd>", dest, perms)
            return m

        real_mounts_norm = [_norm_mount(m) for m in real_mounts_raw]
        mirror_mounts_norm = [_norm_mount(m) for m in mirror_mounts_raw]
        real_expanded = sorted(real.metadata.get("expanded_unreadable_glob_matches", []))
        mirror_expanded = sorted(mirror.metadata.get("expanded_unreadable_glob_matches", []))

        def _mount_sort_key(
            item: tuple[str, str | None, str, str | None],
        ) -> tuple[str, str, str, str]:
            return (item[0], item[1] or "", item[2], item[3] or "")

        return {
            "backend": "bwrap",
            "real_execution_mode": real.metadata["compiler_execution_mode"],
            "mirror_execution_mode": mirror.metadata["compiler_execution_mode"],
            "upstream_driver": real.metadata.get("upstream_driver"),
            "upstream_binary_sha256": real.metadata.get("upstream_binary_sha256"),
            "exact_argv_match": real.raw_artifact == mirror.raw_artifact,
            "flags_match": real.bwrap.flags == mirror.bwrap.flags,
            "mount_multiset_match": (
                sorted(real_mounts_raw, key=_mount_sort_key)
                == sorted(mirror_mounts_raw, key=_mount_sort_key)
            ),
            "normalized_mount_multiset_match": (
                sorted(real_mounts_norm, key=_mount_sort_key)
                == sorted(mirror_mounts_norm, key=_mount_sort_key)
            ),
            "mount_order_match": real_mounts_raw == mirror_mounts_raw,
            "only_in_real_mounts": sorted(
                set(real_mounts_norm) - set(mirror_mounts_norm),
                key=_mount_sort_key,
            ),
            "only_in_mirror_mounts": sorted(
                set(mirror_mounts_norm) - set(real_mounts_norm),
                key=_mount_sort_key,
            ),
            "real_expanded_globs": real_expanded,
            "mirror_expanded_globs": mirror_expanded,
            "expanded_globs_match": real_expanded == mirror_expanded,
            "real_rejected_globs": list(real.metadata.get("rejected_linux_globs", [])),
            "mirror_rejected_globs": list(mirror.metadata.get("rejected_linux_globs", [])),
        }

    raise ValueError(f"Unsupported backend for differential check: {backend!r}")
