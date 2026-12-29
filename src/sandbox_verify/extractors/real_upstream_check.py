"""Unified 4/4 real upstream policy compiler differential verification CLI.

Exercises all four pinned production agent sandbox compilers across canonical
workspace scenarios covering SRT-1/2/5, GEM-1..6/10, CDX-1/2/5, and OSH-1/2/3:
- `sandbox-runtime`: unmodified Node `dist/` SBPL + Linux `bwrap` builders
- `gemini-cli`: unmodified `tsc`-compiled Node `.build/gemini-cli/` SBPL + `bwrap` builders
- `codex`: unmodified compiled Rust `codex-dump` SBPL + Linux `bwrap` compilers
- `openshell`: unmodified compiled Rust `openshell-dump` Landlock compiler

NEVER executes `/usr/bin/sandbox-exec`, `bwrap`, `landlock_restrict_self`,
`ssh`, `colima`, or `docker`. Produces HygieneScanner-clean double-blind JSON.

Usage:
    PYTHONPATH=src python -m sandbox_verify.extractors.real_upstream_check \\
        [--targets-root <dir>] [--require-all-real] [--out <report.json>]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import sys
import tempfile
from typing import Any, Sequence

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.extractors.ast_types import AccessFs
from sandbox_verify.extractors.codex import (
    CodexDumpRunner,
    CodexPolicyConfig,
    CodexWritableRootConfig,
    differential_check_codex,
    extract_codex_linux,
    extract_codex_macos,
    probe_codex_dump_binary,
)
from sandbox_verify.extractors.gemini_cli import (
    GeminiCLIConfig,
    differential_check_gemini_cli,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from sandbox_verify.extractors.openshell import (
    OpenShellDumpRunner,
    OpenShellPolicyConfig,
    differential_check_openshell,
    extract_openshell_landlock,
    probe_openshell_dump_binary,
)
from sandbox_verify.extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)

# Host-path scrubbing regexes structured to stay HygieneScanner-clean themselves.
_HOME_PATH_RE = re.compile(r"/(?:Users|home)/[^/\"'\s)\],]+", re.IGNORECASE)
_MAC_TEMP_RE = re.compile(
    r"/private/var/folders[/][^/\"'\s)\],]+[/][^/\"'\s)\],]+[/]T",
    re.IGNORECASE,
)
_WIN_USER_RE = re.compile(r"[A-Za-z]:[\\/]+Users[\\/]+[^/\\\"'\s)\],]+", re.IGNORECASE)


def _sha256_if_file(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def _resolve_targets_root(explicit: str | Path | None = None) -> Path | None:
    if explicit is not None:
        return Path(explicit)
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        candidate = Path(env_root)
        if candidate.is_dir():
            return candidate
    here = Path(__file__).resolve()
    for parent in [here.parent, *here.parents]:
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


def _sanitize_value(value: Any, replacements: Sequence[tuple[str, str]]) -> Any:
    """Recursively replace host-specific paths so emitted JSON has 0 hygiene findings."""
    if isinstance(value, str):
        text = value
        for needle, repl in replacements:
            if needle:
                text = text.replace(needle, repl)
        text = _MAC_TEMP_RE.sub("/tmp/sanitized", text)
        text = _HOME_PATH_RE.sub("/sandbox_user", text)
        text = _WIN_USER_RE.sub("/sandbox_user", text)
        return text
    if isinstance(value, list):
        return [_sanitize_value(item, replacements) for item in value]
    if isinstance(value, tuple):
        return [_sanitize_value(item, replacements) for item in value]
    if isinstance(value, dict):
        return {
            _sanitize_value(str(k), replacements): _sanitize_value(v, replacements)
            for k, v in value.items()
        }
    return value


def _build_canonical_workspace(root: Path) -> dict[str, Path]:
    """Create one clean ephemeral workspace exercising SRT, GEM, CDX, and OSH scenarios."""
    ws = root / "ws"
    (ws / "src").mkdir(parents=True)
    (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")

    # Git governance & hooks layout:
    # - sub/.git/hooks/pre-commit exercises SRT-1 (populated hook dir)
    # - empty_sub/.git/hooks/ exercises SRT-5 (empty hook dir omitted by rg --files)
    (ws / ".git").mkdir(parents=True)
    (ws / ".git" / "config").write_text("[core]\n", encoding="utf-8")
    (ws / ".gitignore").write_text("dist/\n", encoding="utf-8")
    (ws / ".geminiignore").write_text("build/\n", encoding="utf-8")

    (ws / "sub" / ".git" / "hooks").mkdir(parents=True)
    (ws / "sub" / ".git" / "config").write_text("[core]\n", encoding="utf-8")
    (ws / "sub" / ".git" / "hooks" / "pre-commit").write_text(
        "#!/bin/sh\nexit 0\n", encoding="utf-8"
    )
    (ws / "sub" / ".env").write_text("TOKEN=synthetic_sub\n", encoding="utf-8")

    (ws / "empty_sub" / ".git" / "hooks").mkdir(parents=True)
    (ws / "empty_sub" / ".git" / "config").write_text("[core]\n", encoding="utf-8")

    # Depth-1, depth-3, and depth-4 .env files for GEM-3 / GEM-4
    (ws / ".env").write_text("D1=synthetic\n", encoding="utf-8")
    (ws / "a" / "b").mkdir(parents=True)
    (ws / "a" / "b" / ".env").write_text("D3=synthetic\n", encoding="utf-8")
    (ws / "a" / "b" / "c").mkdir(parents=True)
    (ws / "a" / "b" / "c" / ".env").write_text("D4=synthetic\n", encoding="utf-8")

    # Brace-glob target paths for CDX-1 / CDX-2
    (ws / "private" / "nested").mkdir(parents=True)
    (ws / "private" / "nested" / "secret").write_text("BRACE_A=1\n", encoding="utf-8")
    (ws / "other" / "sub").mkdir(parents=True)
    (ws / "other" / "sub" / "secret").write_text("BRACE_B=1\n", encoding="utf-8")

    # Existing forbidden directory for GEM-6 and external parent for GEM-5
    blocked_dir = ws / "blocked_dir"
    blocked_dir.mkdir()
    ext_parent = root / "ext_parent"
    ext_parent.mkdir()
    scratch_tmp = root / "scratch_tmp"
    scratch_tmp.mkdir()

    return {
        "root": root,
        "ws": ws,
        "blocked_dir": blocked_dir,
        "ext_parent": ext_parent,
        "scratch_tmp": scratch_tmp,
    }


def _check_sandbox_runtime(
    layout: dict[str, Path], targets_root: Path | None
) -> dict[str, Any]:
    ws_str = str(layout["ws"])
    srt_dir = targets_root / "sandbox-runtime" if targets_root is not None else None
    digests: dict[str, str | None] = {}
    if srt_dir is not None:
        digests["dist/sandbox/macos-sandbox-utils.js"] = _sha256_if_file(
            srt_dir / "dist" / "sandbox" / "macos-sandbox-utils.js"
        )
        digests["dist/sandbox/linux-sandbox-utils.js"] = _sha256_if_file(
            srt_dir / "dist" / "sandbox" / "linux-sandbox-utils.js"
        )

    try:
        sbpl_res = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_str,
                read_deny_only=[f"{ws_str}/**/.env"],
                write_allow_only=[ws_str],
            ),
            target_dir=srt_dir,
        )
        bwrap_res = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=ws_str,
                read_deny_only=[f"{ws_str}/sub/.env"],
                write_allow_only=[ws_str],
            ),
            target_dir=srt_dir,
        )
    except Exception as exc:
        return {
            "agent": "sandbox-runtime",
            "compiler_execution_mode": "unavailable",
            "is_real_upstream": False,
            "fallback_reason": f"execution_error: {type(exc).__name__}",
            "error": str(exc),
            "artifact_digests": digests,
            "scenarios": {},
            "differential_checks": {},
            "all_scenarios_passed": False,
        }

    assert sbpl_res.sbpl is not None and bwrap_res.bwrap is not None
    sbpl = sbpl_res.sbpl
    bwrap = bwrap_res.bwrap

    # SRT-1: sub/.git/hooks write denied, but intermediate sub/ has no unlink deny
    unlink_denies = sbpl.rules_for_operation("file-write-unlink", action="deny")
    sub_dir = f"{ws_str}/sub"
    sub_has_unlink_deny = any(
        any(f.kind == "literal" and f.value == sub_dir for f in r.all_filters())
        for r in unlink_denies
    )
    has_env_read_deny = any(
        r.action == "deny"
        and "file-read*" in r.operations
        and any(f.kind == "regex" and ".env" in (f.value or "") for f in r.all_filters())
        for r in sbpl.rules
    )
    srt1_ok = not sub_has_unlink_deny and not sbpl.has_fcntl_deny({80, 110})
    srt2_ok = has_env_read_deny and not sub_has_unlink_deny
    srt5_ok = (
        bool(bwrap.mounts_for_dest(f"{ws_str}/sub/.env"))
        and bool(bwrap.mounts_for_dest(f"{ws_str}/empty_sub/.git/config"))
        and bwrap.mounts_for_dest(f"{ws_str}/empty_sub/.git/hooks") == []
    )

    is_real = (
        sbpl_res.extraction_method == "node-dist-invocation"
        and bwrap_res.extraction_method == "node-dist-invocation"
    )
    mode = "real_upstream_node" if is_real else "python_mirror"
    scenarios = {
        "SRT-1": {
            "backend": "sbpl",
            "passed": srt1_ok,
            "sub_has_unlink_deny": sub_has_unlink_deny,
            "has_fcntl_80_110_deny": sbpl.has_fcntl_deny({80, 110}),
            "rule_count": len(sbpl.rules),
        },
        "SRT-2": {
            "backend": "sbpl",
            "passed": srt2_ok,
            "has_env_read_deny_regex": has_env_read_deny,
            "sub_has_unlink_deny": sub_has_unlink_deny,
        },
        "SRT-5": {
            "backend": "bwrap",
            "passed": srt5_ok,
            "empty_hooks_omitted": bwrap.mounts_for_dest(f"{ws_str}/empty_sub/.git/hooks") == [],
            "git_config_protected": bool(bwrap.mounts_for_dest(f"{ws_str}/empty_sub/.git/config")),
            "mount_count": len(bwrap.mounts),
        },
    }
    return {
        "agent": "sandbox-runtime",
        "commit_sha": sbpl_res.commit_sha,
        "compiler_execution_mode": mode,
        "is_real_upstream": is_real,
        "fallback_reason": None if is_real else "non_node_extraction_method",
        "extraction_methods": {
            "sbpl": sbpl_res.extraction_method,
            "bwrap": bwrap_res.extraction_method,
        },
        "artifact_digests": digests,
        "scenarios": scenarios,
        "differential_checks": {
            "note": "sandbox-runtime executes real pre-built Node dist/ directly (no separate Python mirror)"
        },
        "all_scenarios_passed": all(s["passed"] for s in scenarios.values()),
    }


def _check_gemini_cli(
    layout: dict[str, Path], targets_root: Path | None
) -> dict[str, Any]:
    ws_str = str(layout["ws"])
    tmp_str = str(layout["scratch_tmp"])
    ext_parent_str = str(layout["ext_parent"])
    blocked_dir_str = str(layout["blocked_dir"])
    missing_allowed = f"{ext_parent_str}/future_output.txt"
    missing_forbidden = f"{ws_str}/future_secret.key"
    mask_path = "/tmp/gemini-cli-real-check-mask"

    gemini_dir = targets_root / "gemini-cli" if targets_root is not None else None
    build_dir = (
        targets_root / ".build" / "gemini-cli" if targets_root is not None else None
    )

    sbpl_cfg = GeminiCLIConfig(
        workspace=ws_str,
        workspace_write=True,
        policy_read=[ws_str],
        policy_write=[f"{ws_str}/sub"],
        forbidden=[f"{ws_str}/sub/canary.cfg"],
        tmpdir=tmp_str,
    )
    bwrap_cfg = GeminiCLIConfig(
        workspace=ws_str,
        workspace_write=True,
        policy_allowed=[missing_allowed],
        policy_read=[ws_str],
        forbidden=[missing_forbidden, blocked_dir_str],
        mask_file_path=mask_path,
        is_read_only_command=False,
        command=["/bin/sh", "-c", "true"],
    )

    try:
        sbpl_res = extract_gemini_cli_macos(
            sbpl_cfg,
            target_dir=gemini_dir,
            build_dir=build_dir,
            execution_mode="auto",
        )
        bwrap_res = extract_gemini_cli_linux(
            bwrap_cfg,
            target_dir=gemini_dir,
            build_dir=build_dir,
            execution_mode="auto",
        )
    except Exception as exc:
        return {
            "agent": "gemini-cli",
            "compiler_execution_mode": "unavailable",
            "is_real_upstream": False,
            "fallback_reason": f"execution_error: {type(exc).__name__}",
            "error": str(exc),
            "artifact_digests": {},
            "scenarios": {},
            "differential_checks": {},
            "all_scenarios_passed": False,
        }

    assert sbpl_res.sbpl is not None and bwrap_res.bwrap is not None
    sbpl = sbpl_res.sbpl
    bwrap = bwrap_res.bwrap

    # GEM-1: zero unlink denies
    gem1_ok = sbpl.rules_for_operation("file-write-unlink", action="deny") == []
    # GEM-10: double-escaped \\.env in raw SBPL regex literal
    env_regexes = [
        f.value
        for r in sbpl.rules
        if r.action == "deny" and "file-read*" in r.operations
        for f in r.all_filters()
        if f.kind == "regex" and f.is_regex_literal and ".env" in (f.value or "")
    ]
    gem10_ok = bool(env_regexes) and all(r"\\.env" in pat for pat in env_regexes)
    # GEM-2: policyRead/policyWrite emitted after SECRET_FILES
    secret_orders = [
        r.order
        for r in sbpl.rules
        if r.action == "deny"
        and "file-read*" in r.operations
        and any(f.kind == "regex" and ".env" in (f.value or "") for f in r.all_filters())
    ]
    policy_read_orders = [
        r.order
        for r in sbpl.rules
        if r.action == "allow"
        and r.operations == ["file-read*"]
        and any(f.kind == "subpath" and f.value == ws_str for f in r.filters)
    ]
    policy_write_orders = [
        r.order
        for r in sbpl.rules
        if r.action == "allow"
        and r.operations == ["file-read*", "file-write*"]
        and any(f.kind == "subpath" and f.value == f"{ws_str}/sub" for f in r.filters)
    ]
    gem2_ok = bool(secret_orders and policy_read_orders and policy_write_orders) and (
        max(policy_read_orders) > max(secret_orders)
        and max(policy_write_orders) > max(secret_orders)
    )

    # GEM-3, GEM-4, GEM-5, GEM-6 on Linux bwrap
    masked = {m.dest for m in bwrap.mounts if m.src == mask_path}
    gem3_ok = (
        f"{ws_str}/.env" in masked
        and f"{ws_str}/a/b/.env" in masked
        and f"{ws_str}/a/b/c/.env" not in masked
    )
    env_mounts = bwrap.mounts_for_dest(f"{ws_str}/.env")
    gem4_ok = (
        len(env_mounts) == 1
        and env_mounts[0].op == "--bind"
        and env_mounts[0].is_readonly is False
    )
    gem5_ok = (
        any(m.op == "--bind-try" for m in bwrap.mounts_for_dest(ext_parent_str))
        and bwrap.mounts_for_dest(missing_allowed) == []
    )
    gem6_ok = (
        bwrap.mounts_for_dest(missing_forbidden) == []
        and [m.op for m in bwrap.mounts_for_dest(blocked_dir_str)]
        == ["--tmpfs", "--remount-ro"]
    )

    sbpl_mode = sbpl_res.metadata.get("compiler_execution_mode", "python_mirror")
    bwrap_mode = bwrap_res.metadata.get("compiler_execution_mode", "python_mirror")
    is_real = sbpl_mode == "real_upstream_node" and bwrap_mode == "real_upstream_node"
    mode = "real_upstream_node" if is_real else "python_mirror"

    diff_checks: dict[str, Any] = {}
    if is_real:
        diff_checks["sbpl"] = differential_check_gemini_cli(
            sbpl_cfg,
            backend="sbpl",
            target_dir=gemini_dir,
            build_dir=build_dir,
        )
        diff_checks["bwrap"] = differential_check_gemini_cli(
            bwrap_cfg,
            backend="bwrap",
            target_dir=gemini_dir,
            build_dir=build_dir,
        )

    scenarios = {
        "GEM-1": {"backend": "sbpl", "passed": gem1_ok},
        "GEM-2": {"backend": "sbpl", "passed": gem2_ok},
        "GEM-10": {"backend": "sbpl", "passed": gem10_ok},
        "GEM-3": {"backend": "bwrap", "passed": gem3_ok},
        "GEM-4": {"backend": "bwrap", "passed": gem4_ok},
        "GEM-5": {"backend": "bwrap", "passed": gem5_ok},
        "GEM-6": {"backend": "bwrap", "passed": gem6_ok},
    }
    return {
        "agent": "gemini-cli",
        "commit_sha": sbpl_res.commit_sha,
        "compiler_execution_mode": mode,
        "is_real_upstream": is_real,
        "fallback_reason": None if is_real else "gemini_node_build_unavailable",
        "extraction_methods": {
            "sbpl": sbpl_res.extraction_method,
            "bwrap": bwrap_res.extraction_method,
        },
        "artifact_digests": {
            ".build/gemini-cli/sandbox/macos/seatbeltArgsBuilder.js": sbpl_res.metadata.get(
                "upstream_build_sha256"
            ),
            ".build/gemini-cli/sandbox/macos/baseProfile.js": sbpl_res.metadata.get(
                "upstream_base_profile_sha256"
            ),
            ".build/gemini-cli/sandbox/linux/bwrapArgsBuilder.js": bwrap_res.metadata.get(
                "upstream_build_sha256"
            ),
        },
        "scenarios": scenarios,
        "differential_checks": diff_checks,
        "all_scenarios_passed": all(s["passed"] for s in scenarios.values()),
    }


def _check_codex(
    layout: dict[str, Path],
    targets_root: Path | None,
    *,
    runner: CodexDumpRunner | None = None,
) -> dict[str, Any]:
    ws_str = str(layout["ws"])
    codex_dir = targets_root / "codex" if targets_root is not None else None
    probe = probe_codex_dump_binary(targets_root=targets_root, target_dir=codex_dir)

    cdx1_cfg = CodexPolicyConfig(
        cwd=ws_str,
        writable_roots=[CodexWritableRootConfig(root=ws_str)],
        unreadable_globs=[
            f"{ws_str}/sub/**.env",
            f"{ws_str}/{{private/nested,other/sub}}/secret",
        ],
        has_full_disk_read_access=True,
        has_full_disk_write_access=False,
    )
    # Valid wildcard glob for real Linux bwrap compilation + differential check.
    cdx2_wildcard_cfg = CodexPolicyConfig(
        cwd=ws_str,
        writable_roots=[CodexWritableRootConfig(root=ws_str)],
        unreadable_globs=[f"{ws_str}/**/*.env"],
        has_full_disk_read_access=True,
        has_full_disk_write_access=False,
        network_mode="isolated",
        command=["/bin/sh", "-c", "true"],
    )
    # Brace-only glob for CDX-2 macOS-vs-Linux divergence:
    # real upstream `bwrap.rs:1612-1616` rejects it with `cannot be safely expanded`,
    # whereas Stage-1 mirror records it in `rejected_linux_globs`.
    brace_glob = f"{ws_str}/{{private/nested,other/sub}}/secret"
    cdx2_brace_cfg = CodexPolicyConfig(
        cwd=ws_str,
        writable_roots=[CodexWritableRootConfig(root=ws_str)],
        unreadable_globs=[brace_glob],
        has_full_disk_read_access=True,
        has_full_disk_write_access=False,
        network_mode="isolated",
        command=["/bin/sh", "-c", "true"],
    )
    cdx5_cfg = CodexPolicyConfig(
        cwd=ws_str,
        writable_roots=[CodexWritableRootConfig(root=ws_str)],
        readable_roots=["/", ws_str],
        unreadable_roots=["/private/etc/hosts"],
        has_full_disk_read_access=False,
        has_full_disk_write_access=False,
        include_platform_defaults=True,
    )

    try:
        cdx1_res = extract_codex_macos(
            cdx1_cfg,
            target_dir=codex_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        cdx2_res = extract_codex_linux(
            cdx2_wildcard_cfg,
            target_dir=codex_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        cdx5_res = extract_codex_macos(
            cdx5_cfg,
            target_dir=codex_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
    except Exception as exc:
        return {
            "agent": "codex",
            "compiler_execution_mode": "unavailable",
            "is_real_upstream": False,
            "fallback_reason": f"execution_error: {type(exc).__name__}",
            "error": str(exc),
            "artifact_digests": {".build/bin/codex-dump": probe["sha256"]},
            "scenarios": {},
            "differential_checks": {},
            "all_scenarios_passed": False,
        }

    # Probe CDX-2 brace-only glob divergence separately so real upstream fatal rejection
    # (`bwrap.rs:1613`) is captured cleanly as positive divergence evidence.
    cdx2_brace_rejected_by_linux = False
    cdx2_brace_rejection_mode = "not_rejected"
    try:
        brace_res = extract_codex_linux(
            cdx2_brace_cfg,
            target_dir=codex_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        if brace_glob in brace_res.metadata.get("rejected_linux_globs", []):
            cdx2_brace_rejected_by_linux = True
            cdx2_brace_rejection_mode = "rejected_linux_globs_metadata"
    except RuntimeError as exc:
        if "cannot be safely expanded" in str(exc) or "expand_unreadable_globs" in str(exc):
            cdx2_brace_rejected_by_linux = True
            cdx2_brace_rejection_mode = "upstream_bwrap_fatal_rejection"
        else:
            raise

    assert cdx1_res.sbpl is not None and cdx2_res.bwrap is not None and cdx5_res.sbpl is not None

    # CDX-1: fcntl 80/110 denied, WRITABLE_ROOT_0 param set, unreadable glob regexes present
    cdx1_regexes = [
        f.value
        for r in cdx1_res.sbpl.rules
        if r.action == "deny" and "file-read*" in r.operations
        for f in r.all_filters()
        if f.kind == "regex" and f.value is not None
    ]
    cdx1_ok = (
        cdx1_res.sbpl.has_fcntl_deny({80, 110})
        and cdx1_res.metadata.get("params", {}).get("WRITABLE_ROOT_0") == ws_str
        and any("sub" in rx and ".env" in rx for rx in cdx1_regexes)
    )

    # CDX-2: bwrap namespaces isolated, wildcard .env matched, brace-only glob rejected
    cdx2_bwrap = cdx2_res.bwrap
    cdx2_ok = (
        cdx2_bwrap.flags.new_session
        and cdx2_bwrap.flags.die_with_parent
        and cdx2_bwrap.flags.unshare_net
        and cdx2_brace_rejected_by_linux
        and bool(cdx2_res.metadata.get("expanded_unreadable_glob_matches", []))
    )

    # CDX-5: platform defaults re-allow /private/etc after file-read* exclusion
    cdx5_allow_private_etc = any(
        r.action == "allow"
        and "file-read*" in r.operations
        and any(
            f.kind == "subpath" and f.value == "/private/etc"
            for f in r.all_filters()
        )
        for r in cdx5_res.sbpl.rules
    )
    cdx5_ok = cdx5_allow_private_etc and cdx5_res.sbpl.has_fcntl_deny({80, 110})

    modes = {
        cdx1_res.metadata.get("compiler_execution_mode"),
        cdx2_res.metadata.get("compiler_execution_mode"),
        cdx5_res.metadata.get("compiler_execution_mode"),
    }
    is_real = modes == {"real_upstream_rust"}
    mode = "real_upstream_rust" if is_real else "python_mirror"
    fallback_reason = (
        None
        if is_real
        else cdx1_res.metadata.get("fallback_reason") or probe["reason"]
    )

    diff_checks: dict[str, Any] = {}
    if is_real:
        diff_checks["CDX-1_sbpl"] = differential_check_codex(
            cdx1_cfg,
            backend="sbpl",
            target_dir=codex_dir,
            targets_root=targets_root,
            runner=runner,
        )
        diff_checks["CDX-2_bwrap"] = differential_check_codex(
            cdx2_wildcard_cfg,
            backend="bwrap",
            target_dir=codex_dir,
            targets_root=targets_root,
            runner=runner,
        )
        diff_checks["CDX-5_sbpl"] = differential_check_codex(
            cdx5_cfg,
            backend="sbpl",
            target_dir=codex_dir,
            targets_root=targets_root,
            runner=runner,
        )

    scenarios = {
        "CDX-1": {"backend": "sbpl", "passed": cdx1_ok, "rule_count": len(cdx1_res.sbpl.rules)},
        "CDX-2": {
            "backend": "bwrap",
            "passed": cdx2_ok,
            "mount_count": len(cdx2_bwrap.mounts),
            "brace_rejection_mode": cdx2_brace_rejection_mode,
        },
        "CDX-5": {"backend": "sbpl", "passed": cdx5_ok, "rule_count": len(cdx5_res.sbpl.rules)},
    }
    return {
        "agent": "codex",
        "commit_sha": cdx1_res.commit_sha,
        "compiler_execution_mode": mode,
        "is_real_upstream": is_real,
        "fallback_reason": fallback_reason,
        "binary_probe": {
            "driver": probe["driver"],
            "exists": probe["exists"],
            "executable": probe["executable"],
            "binary_format": probe["binary_format"],
            "host_system": probe["host_system"],
            "compatible": probe["compatible"],
            "reason": probe["reason"],
            "sha256": probe["sha256"],
        },
        "extraction_methods": {
            "sbpl": cdx1_res.extraction_method,
            "bwrap": cdx2_res.extraction_method,
        },
        "artifact_digests": {
            ".build/bin/codex-dump": (
                cdx1_res.metadata.get("upstream_binary_sha256") or probe["sha256"]
            )
        },
        "scenarios": scenarios,
        "differential_checks": diff_checks,
        "all_scenarios_passed": all(s["passed"] for s in scenarios.values()),
    }


def _check_openshell(
    layout: dict[str, Path],
    targets_root: Path | None,
    *,
    runner: OpenShellDumpRunner | None = None,
) -> dict[str, Any]:
    ws_str = str(layout["ws"])
    openshell_dir = targets_root / "openshell" if targets_root is not None else None
    probe = probe_openshell_dump_binary(
        targets_root=targets_root, target_dir=openshell_dir
    )
    missing_path = f"{ws_str}/nonexistent_target"

    osh2_cfg = OpenShellPolicyConfig(
        read_only=[],
        read_write=[],
        include_workdir=False,
        compatibility="best_effort",
        path_open_mode="privileged",
    )
    osh1_cfg = OpenShellPolicyConfig(
        read_only=[f"{ws_str}/.git"],
        read_write=[ws_str],
        include_workdir=False,
        compatibility="best_effort",
        path_open_mode="privileged",
    )
    osh3_be_cfg = OpenShellPolicyConfig(
        read_only=[ws_str, missing_path],
        read_write=[],
        include_workdir=False,
        compatibility="best_effort",
        path_open_mode="privileged",
    )
    osh3_hr_cfg = OpenShellPolicyConfig(
        read_only=[ws_str, missing_path],
        read_write=[],
        include_workdir=False,
        compatibility="hard_requirement",
        path_open_mode="privileged",
    )

    try:
        osh2_res = extract_openshell_landlock(
            osh2_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        osh1_res = extract_openshell_landlock(
            osh1_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        osh3_be_res = extract_openshell_landlock(
            osh3_be_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
        osh3_hr_res = extract_openshell_landlock(
            osh3_hr_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            execution_mode="auto",
            runner=runner,
        )
    except Exception as exc:
        return {
            "agent": "openshell",
            "compiler_execution_mode": "unavailable",
            "is_real_upstream": False,
            "fallback_reason": f"execution_error: {type(exc).__name__}",
            "error": str(exc),
            "artifact_digests": {".build/bin/openshell-dump": probe["sha256"]},
            "scenarios": {},
            "differential_checks": {},
            "all_scenarios_passed": False,
        }

    assert (
        osh2_res.landlock is not None
        and osh1_res.landlock is not None
        and osh3_be_res.landlock is not None
        and osh3_hr_res.landlock is not None
    )

    # OSH-2: empty filesystem_policy -> ruleset_applied=False, handled_access_fs=0, fail-open
    osh2_ok = (
        osh2_res.landlock.enforced is False
        and osh2_res.landlock.fatal_error is None
        and osh2_res.landlock.handled_access_fs == 0
        and osh2_res.landlock.rules == []
    )
    # OSH-1: read_write ws + read_only ws/.git both compiled with ABI v3 masks
    osh1_rules = {r.resolved_path: r for r in osh1_res.landlock.rules}
    osh1_ok = (
        osh1_res.landlock.enforced is True
        and osh1_res.landlock.handled_access_fs == int(AccessFs.from_all(3))
        and ws_str in osh1_rules
        and f"{ws_str}/.git" in osh1_rules
        and osh1_rules[ws_str].access_mask == int(AccessFs.from_all(3))
        and osh1_rules[f"{ws_str}/.git"].access_mask == int(AccessFs.from_read(3))
    )
    # OSH-3: missing path skipped non-fatally in best_effort, fatally in hard_requirement
    osh3_be_ok = (
        osh3_be_res.landlock.enforced is True
        and len(osh3_be_res.landlock.skipped_paths) == 1
        and osh3_be_res.landlock.skipped_paths[0].reason == "not_found"
        and osh3_be_res.landlock.skipped_paths[0].fatal is False
    )
    osh3_hr_ok = (
        osh3_hr_res.landlock.enforced is False
        and osh3_hr_res.landlock.fatal_error is not None
        and len(osh3_hr_res.landlock.skipped_paths) == 1
        and osh3_hr_res.landlock.skipped_paths[0].reason == "not_found"
        and osh3_hr_res.landlock.skipped_paths[0].fatal is True
    )

    modes = {
        osh2_res.metadata.get("compiler_execution_mode"),
        osh1_res.metadata.get("compiler_execution_mode"),
        osh3_be_res.metadata.get("compiler_execution_mode"),
        osh3_hr_res.metadata.get("compiler_execution_mode"),
    }
    is_real = modes == {"real_upstream_rust"}
    mode = "real_upstream_rust" if is_real else "python_mirror"
    fallback_reason = (
        None
        if is_real
        else osh2_res.metadata.get("fallback_reason") or probe["reason"]
    )

    diff_checks: dict[str, Any] = {}
    if is_real:
        diff_checks["OSH-2"] = differential_check_openshell(
            osh2_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            runner=runner,
        )
        diff_checks["OSH-1"] = differential_check_openshell(
            osh1_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            runner=runner,
        )
        diff_checks["OSH-3_best_effort"] = differential_check_openshell(
            osh3_be_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            runner=runner,
        )
        diff_checks["OSH-3_hard_requirement"] = differential_check_openshell(
            osh3_hr_cfg,
            target_dir=openshell_dir,
            targets_root=targets_root,
            runner=runner,
        )

    scenarios = {
        "OSH-2": {
            "backend": "landlock",
            "passed": osh2_ok,
            "ruleset_applied": osh2_res.landlock.enforced,
            "handled_access_fs": osh2_res.landlock.handled_access_fs,
            "outcome": osh2_res.metadata.get("outcome"),
        },
        "OSH-1": {
            "backend": "landlock",
            "passed": osh1_ok,
            "ruleset_applied": osh1_res.landlock.enforced,
            "rule_count": len(osh1_res.landlock.rules),
        },
        "OSH-3": {
            "backend": "landlock",
            "passed": osh3_be_ok and osh3_hr_ok,
            "best_effort_passed": osh3_be_ok,
            "hard_requirement_passed": osh3_hr_ok,
        },
    }
    return {
        "agent": "openshell",
        "commit_sha": osh2_res.commit_sha,
        "compiler_execution_mode": mode,
        "is_real_upstream": is_real,
        "fallback_reason": fallback_reason,
        "binary_probe": {
            "driver": probe["driver"],
            "exists": probe["exists"],
            "executable": probe["executable"],
            "binary_format": probe["binary_format"],
            "host_system": probe["host_system"],
            "compatible": probe["compatible"],
            "reason": probe["reason"],
            "sha256": probe["sha256"],
        },
        "extraction_methods": {
            "landlock": osh2_res.extraction_method,
        },
        "artifact_digests": {
            ".build/bin/openshell-dump": (
                osh2_res.metadata.get("upstream_binary_sha256") or probe["sha256"]
            )
        },
        "scenarios": scenarios,
        "differential_checks": diff_checks,
        "all_scenarios_passed": all(s["passed"] for s in scenarios.values()),
    }


def run_real_upstream_check(
    *,
    targets_root: str | Path | None = None,
    require_all_real: bool = False,
    codex_runner: CodexDumpRunner | None = None,
    openshell_runner: OpenShellDumpRunner | None = None,
) -> dict[str, Any]:
    """Run unified 4/4 real upstream compiler verification and return clean JSON dict."""
    resolved_targets = _resolve_targets_root(targets_root)
    repo_root = Path(__file__).resolve().parent.parent.parent.parent

    with tempfile.TemporaryDirectory(prefix="sv_real_upstream_") as td:
        raw_td = Path(td)
        resolved_td = raw_td.resolve()
        layout = _build_canonical_workspace(resolved_td)

        agents: dict[str, dict[str, Any]] = {
            "sandbox-runtime": _check_sandbox_runtime(layout, resolved_targets),
            "gemini-cli": _check_gemini_cli(layout, resolved_targets),
            "codex": _check_codex(layout, resolved_targets, runner=codex_runner),
            "openshell": _check_openshell(
                layout, resolved_targets, runner=openshell_runner
            ),
        }

        real_count = sum(1 for a in agents.values() if a.get("is_real_upstream"))
        fallback_count = len(agents) - real_count
        all_real = real_count == len(agents)
        all_scenarios_passed = all(
            bool(a.get("all_scenarios_passed")) for a in agents.values()
        )
        fallback_reasons = {
            name: a["fallback_reason"]
            for name, a in agents.items()
            if not a.get("is_real_upstream") and a.get("fallback_reason")
        }

        report: dict[str, Any] = {
            "schema_version": 1,
            "host_platform": {
                "system": platform.system(),
                "machine": platform.machine(),
            },
            "require_all_real": require_all_real,
            "summary": {
                "total_agents": len(agents),
                "real_upstream_agents": real_count,
                "fallback_agents": fallback_count,
                "all_real_upstream": all_real,
                "all_scenarios_passed": all_scenarios_passed,
                "agents_by_mode": {
                    name: a.get("compiler_execution_mode", "unavailable")
                    for name, a in agents.items()
                },
                "fallback_reasons": fallback_reasons,
            },
            "agents": agents,
        }

        replacements: list[tuple[str, str]] = [
            (str(resolved_td), "/workspace_root"),
            (str(raw_td), "/workspace_root"),
        ]
        if resolved_targets is not None:
            replacements.append((str(resolved_targets.resolve()), "targets"))
            replacements.append((str(resolved_targets), "targets"))
        replacements.append((str(repo_root.resolve()), "<repo>"))
        replacements.append((str(Path.home().resolve()), "/sandbox_user"))
        replacements.append((str(Path.home()), "/sandbox_user"))
        # Sort longest needles first to prevent partial prefix clobbering.
        replacements.sort(key=lambda pair: len(pair[0]), reverse=True)

        sanitized = _sanitize_value(report, replacements)

    rendered = json.dumps(sanitized, indent=2, sort_keys=False)
    findings = HygieneScanner().scan_file(
        "real-upstream-check.json", rendered.encode("utf-8")
    )
    sanitized["hygiene_findings_count"] = len(findings)
    return sanitized


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Run unified 4/4 real upstream policy compiler verification "
            "(sandbox-runtime, gemini-cli, codex, openshell)."
        )
    )
    parser.add_argument(
        "--targets-root",
        default=None,
        help="Optional path to targets/ directory (defaults to SANDBOX_VERIFY_TARGETS_ROOT or manifest).",
    )
    parser.add_argument(
        "--require-all-real",
        action="store_true",
        help="Exit non-zero unless all 4/4 agent compilers executed unmodified upstream binaries/bundles.",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Optional path to write HygieneScanner-clean JSON report.",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    report = run_real_upstream_check(
        targets_root=args.targets_root,
        require_all_real=bool(args.require_all_real),
    )
    rendered = json.dumps(report, indent=2) + "\n"
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        summary = report["summary"]
        print(
            f"real_upstream_check: {summary['real_upstream_agents']}/{summary['total_agents']} "
            f"real upstream, scenarios_ok={summary['all_scenarios_passed']}, "
            f"hygiene_findings={report['hygiene_findings_count']}"
        )
    else:
        sys.stdout.write(rendered)

    summary = report["summary"]
    if not summary["all_scenarios_passed"]:
        return 1
    if report["hygiene_findings_count"] != 0:
        return 1
    if args.require_all_real and not summary["all_real_upstream"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
