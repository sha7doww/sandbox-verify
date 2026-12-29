"""Anthropic `sandbox-runtime` policy extractor via real pre-built Node JS invocation.

Invokes Node directly against the pinned pre-built JavaScript bundles in
`targets/sandbox-runtime/dist/sandbox/`:
- `macos-sandbox-utils.js` -> `wrapCommandWithSandboxMacOS` (captures unmodified SBPL)
- `linux-sandbox-utils.js` -> `wrapCommandWithSandboxLinux` (captures unmodified bwrap argv)

NEVER executes `/usr/bin/sandbox-exec` or `bwrap`!
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
from typing import Any

from sandbox_verify.extractors.ast_types import (
    SourceProvenance,
    TargetExtractionResult,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_shell_command
from sandbox_verify.extractors.sbpl_parser import parse_sbpl

DEFAULT_SRT_COMMIT = "49abe53d05cc28c6de5cf9d556aa397598608ffd"
# Sentinel path guarantees `fs.statSync(bwrap)` in `bwrapCanDisableUserns` fails ENOENT
# and never spawns any external `bwrap` binary even on hosts where bwrap is installed.
_NO_EXEC_BWRAP_SENTINEL = "/__sandbox_verify_no_exec__/bwrap"


def _locate_manifest() -> tuple[Path, dict[str, Any]]:
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
        candidate = parent / "targets-manifest.json"
        if candidate.is_file():
            return candidate, json.loads(candidate.read_text(encoding="utf-8"))
    return Path("targets-manifest.json"), {}


def _resolve_srt_target(target_dir: str | Path | None = None) -> tuple[Path, str]:
    _, manifest = _locate_manifest()
    repo_meta = manifest.get("repos", {}).get("sandbox-runtime", {})
    commit_sha = str(repo_meta.get("commit", DEFAULT_SRT_COMMIT))
    if target_dir is not None:
        return Path(target_dir), commit_sha
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        return Path(env_root) / "sandbox-runtime", commit_sha
    targets_root = manifest.get("targets_root")
    if targets_root:
        return Path(targets_root) / "sandbox-runtime", commit_sha
    return Path("targets/sandbox-runtime"), commit_sha


def _resolve_node_binary(node_bin: str | None = None) -> str:
    if node_bin:
        return node_bin
    for candidate in ("/opt/homebrew/bin/node", shutil.which("node")):
        if candidate and Path(candidate).is_file():
            return candidate
    raise RuntimeError("Node.js binary not found (required for sandbox-runtime extractor)")


def _find_source_line(path: Path, needle: str) -> int | None:
    if not path.is_file():
        return None
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if needle in line:
            return idx
    return None


def _extract_sbpl_from_wrapped_shell_cmd(wrapped_cmd: str) -> tuple[str, list[str]]:
    """Extract the literal `-p <SBPL>` argument passed to `/usr/bin/sandbox-exec`."""
    tokens = shlex.split(wrapped_cmd)
    for i, tok in enumerate(tokens):
        if tok.endswith("sandbox-exec") and i + 2 < len(tokens) and tokens[i + 1] == "-p":
            return tokens[i + 2], tokens
    raise ValueError(
        "Could not locate `/usr/bin/sandbox-exec -p <profile>` in sandbox-runtime output"
    )


@dataclass
class SandboxRuntimeConfig:
    """Declarative policy parameters forwarded to `sandbox-runtime`'s real JS compilers."""

    workspace: str
    command: str = "echo sandbox-verify-probe"
    read_deny_only: list[str] = field(default_factory=list)
    read_allow_within_deny: list[str] = field(default_factory=list)
    write_allow_only: list[str] | None = None
    write_deny_within_allow: list[str] = field(default_factory=list)
    needs_network_restriction: bool = False
    http_proxy_port: int | None = None
    socks_proxy_port: int | None = None
    allow_git_config: bool = False
    allow_pty: bool = False
    allow_by_default: bool = False
    allow_all_unix_sockets: bool = True
    enable_weaker_nested_sandbox: bool = False
    mandatory_deny_search_depth: int = 3
    unset_env_vars: list[str] = field(default_factory=list)
    set_env_vars: dict[str, str] = field(default_factory=dict)
    bin_shell: str = "bash"


_NODE_MACOS_DRIVER = """\
import fs from 'node:fs';
import { pathToFileURL } from 'node:url';

delete process.env.SANDBOX_RUNTIME;
const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
process.chdir(payload.workspace);
const mod = await import(pathToFileURL(payload.modulePath).href);
const wrapped = mod.wrapCommandWithSandboxMacOS(payload.params);
process.stdout.write(JSON.stringify({ wrapped }));
"""

_NODE_LINUX_DRIVER = """\
import fs from 'node:fs';
import { pathToFileURL } from 'node:url';

const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
process.chdir(payload.workspace);
const mod = await import(pathToFileURL(payload.modulePath).href);
try {
  const wrapped = await mod.wrapCommandWithSandboxLinux(payload.params);
  const cwdMandatory = mod.linuxGetCwdMandatoryDenyPaths(
    Boolean(payload.params.allowGitConfig),
  );
  process.stdout.write(JSON.stringify({ wrapped, cwdMandatory }));
} finally {
  mod.cleanupBwrapMountPoints({ force: true });
}
"""


def _build_read_write_params(config: SandboxRuntimeConfig) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    read_cfg: dict[str, Any] | None = None
    if config.read_deny_only or config.read_allow_within_deny:
        read_cfg = {
            "denyOnly": list(config.read_deny_only),
            "allowWithinDeny": list(config.read_allow_within_deny),
        }

    write_cfg: dict[str, Any] | None = None
    if config.write_allow_only is not None:
        write_cfg = {
            "allowOnly": list(config.write_allow_only),
            "denyWithinAllow": list(config.write_deny_within_allow),
        }
    return read_cfg, write_cfg


def extract_sandbox_runtime_macos(
    config: SandboxRuntimeConfig,
    *,
    target_dir: str | Path | None = None,
    node_bin: str | None = None,
) -> TargetExtractionResult:
    """Invoke real `dist/sandbox/macos-sandbox-utils.js` via Node and parse emitted SBPL."""
    srt_root, commit_sha = _resolve_srt_target(target_dir)
    dist_js = srt_root / "dist" / "sandbox" / "macos-sandbox-utils.js"
    src_ts = srt_root / "src" / "sandbox" / "macos-sandbox-utils.ts"
    if not dist_js.is_file():
        raise FileNotFoundError(f"Pre-built sandbox-runtime bundle missing: {dist_js}")

    read_cfg, write_cfg = _build_read_write_params(config)
    params: dict[str, Any] = {
        "command": config.command,
        "needsNetworkRestriction": config.needs_network_restriction,
        "readConfig": read_cfg,
        "writeConfig": write_cfg,
        "allowGitConfig": config.allow_git_config,
        "allowPty": config.allow_pty,
        "allowByDefault": config.allow_by_default,
        "binShell": config.bin_shell,
    }
    if config.http_proxy_port is not None:
        params["httpProxyPort"] = config.http_proxy_port
    if config.socks_proxy_port is not None:
        params["socksProxyPort"] = config.socks_proxy_port
    if config.unset_env_vars:
        params["unsetEnvVars"] = list(config.unset_env_vars)
    if config.set_env_vars:
        params["setEnvVars"] = dict(config.set_env_vars)

    node = _resolve_node_binary(node_bin)
    payload = json.dumps(
        {
            "workspace": str(Path(config.workspace).resolve()),
            "modulePath": str(dist_js.resolve()),
            "params": params,
        }
    )
    proc = subprocess.run(
        [node, "--input-type=module", "-e", _NODE_MACOS_DRIVER],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    wrapped_cmd: str = data["wrapped"]
    sbpl_text, shell_tokens = _extract_sbpl_from_wrapped_shell_cmd(wrapped_cmd)
    parsed = parse_sbpl(sbpl_text)

    read_unlink_line = _find_source_line(src_ts, "function generateReadDenyUnlinkRules(")
    move_block_line = _find_source_line(src_ts, "function moveBlockingFilters(")
    wrap_line = _find_source_line(src_ts, "export function wrapCommandWithSandboxMacOS(")

    provenance = [
        SourceProvenance(
            file="dist/sandbox/macos-sandbox-utils.js",
            symbol="wrapCommandWithSandboxMacOS",
            note="Executed directly via Node.js without invoking /usr/bin/sandbox-exec",
        ),
        SourceProvenance(
            file="src/sandbox/macos-sandbox-utils.ts",
            start_line=read_unlink_line,
            end_line=(read_unlink_line + 58) if read_unlink_line else None,
            symbol="generateReadDenyUnlinkRules",
            note="Pins glob baseDir and ancestors; omits intermediate **/-matched directories",
        ),
        SourceProvenance(
            file="src/sandbox/macos-sandbox-utils.ts",
            start_line=move_block_line,
            end_line=(move_block_line + 23) if move_block_line else None,
            symbol="moveBlockingFilters",
            note="Pins glob baseDir and ancestors; omits intermediate **/-matched directories",
        ),
        SourceProvenance(
            file="src/sandbox/macos-sandbox-utils.ts",
            start_line=wrap_line,
            end_line=(wrap_line + 180) if wrap_line else None,
            symbol="wrapCommandWithSandboxMacOS",
            note="Top-level macOS SBPL profile wrapper",
        ),
    ]

    return TargetExtractionResult(
        target="sandbox-runtime",
        commit_sha=commit_sha,
        backend="sbpl",
        extraction_method="node-dist-invocation",
        raw_artifact=sbpl_text,
        sbpl=parsed,
        provenance=provenance,
        metadata={
            "wrapped_command": wrapped_cmd,
            "wrapped_tokens_count": len(shell_tokens),
            "workspace": str(Path(config.workspace).resolve()),
            "params": params,
        },
    )


def extract_sandbox_runtime_linux(
    config: SandboxRuntimeConfig,
    *,
    target_dir: str | Path | None = None,
    node_bin: str | None = None,
) -> TargetExtractionResult:
    """Invoke real `dist/sandbox/linux-sandbox-utils.js` via Node and parse emitted bwrap argv."""
    srt_root, commit_sha = _resolve_srt_target(target_dir)
    dist_js = srt_root / "dist" / "sandbox" / "linux-sandbox-utils.js"
    src_ts = srt_root / "src" / "sandbox" / "linux-sandbox-utils.ts"
    if not dist_js.is_file():
        raise FileNotFoundError(f"Pre-built sandbox-runtime bundle missing: {dist_js}")

    read_cfg, write_cfg = _build_read_write_params(config)
    params: dict[str, Any] = {
        "command": config.command,
        "needsNetworkRestriction": config.needs_network_restriction,
        "allowAllUnixSockets": config.allow_all_unix_sockets,
        "enableWeakerNestedSandbox": config.enable_weaker_nested_sandbox,
        "mandatoryDenySearchDepth": config.mandatory_deny_search_depth,
        "allowGitConfig": config.allow_git_config,
        "binShell": config.bin_shell,
        "bwrapPath": _NO_EXEC_BWRAP_SENTINEL,
    }
    if read_cfg is not None:
        params["readConfig"] = read_cfg
    if write_cfg is not None:
        params["writeConfig"] = write_cfg
    if config.unset_env_vars:
        params["unsetEnvVars"] = list(config.unset_env_vars)
    if config.set_env_vars:
        params["setEnvVars"] = dict(config.set_env_vars)

    node = _resolve_node_binary(node_bin)
    payload = json.dumps(
        {
            "workspace": str(Path(config.workspace).resolve()),
            "modulePath": str(dist_js.resolve()),
            "params": params,
        }
    )
    proc = subprocess.run(
        [node, "--input-type=module", "-e", _NODE_LINUX_DRIVER],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    wrapped_cmd: str = data["wrapped"]
    cwd_mandatory: list[str] = data.get("cwdMandatory", [])

    parsed = parse_bwrap_shell_command(wrapped_cmd)
    if parsed.binary == _NO_EXEC_BWRAP_SENTINEL:
        parsed.binary = "bwrap"
        if parsed.raw_argv and parsed.raw_argv[0] == _NO_EXEC_BWRAP_SENTINEL:
            parsed.raw_argv[0] = "bwrap"

    fs_line = _find_source_line(src_ts, "async function generateFilesystemArgs(")
    wrap_line = _find_source_line(src_ts, "export async function wrapCommandWithSandboxLinux(")

    provenance = [
        SourceProvenance(
            file="dist/sandbox/linux-sandbox-utils.js",
            symbol="wrapCommandWithSandboxLinux",
            note="Executed directly via Node.js with sentinel bwrapPath (bwrap never spawned)",
        ),
        SourceProvenance(
            file="src/sandbox/linux-sandbox-utils.ts",
            start_line=fs_line,
            end_line=(fs_line + 1400) if fs_line else None,
            symbol="generateFilesystemArgs",
            note="Builds ordered bwrap mounts, ancestor pins, and mandatory deny masks",
        ),
        SourceProvenance(
            file="src/sandbox/linux-sandbox-utils.ts",
            start_line=wrap_line,
            end_line=(wrap_line + 400) if wrap_line else None,
            symbol="wrapCommandWithSandboxLinux",
            note="Top-level Linux bwrap argv builder",
        ),
    ]

    return TargetExtractionResult(
        target="sandbox-runtime",
        commit_sha=commit_sha,
        backend="bwrap",
        extraction_method="node-dist-invocation",
        raw_artifact=list(parsed.raw_argv),
        bwrap=parsed,
        provenance=provenance,
        metadata={
            "wrapped_command": wrapped_cmd,
            "cwd_mandatory_deny_paths": cwd_mandatory,
            "workspace": str(Path(config.workspace).resolve()),
            "params": params,
        },
    )
