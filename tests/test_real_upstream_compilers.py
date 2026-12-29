"""Tests for real compiled upstream compiler execution and Rust dump drivers.

Covers:
1. Real Node execution of unmodified `tsc`-compiled `targets/.build/gemini-cli/`
   (`seatbeltArgsBuilder.js` and `bwrapArgsBuilder.js`) via `gemini_cli_node.mjs`,
   confirming GEM-1, GEM-2, GEM-3, GEM-4, GEM-5, GEM-6, and GEM-10 (`\\\\.env`)
   directly from real upstream compiled TypeScript.
2. Differential checks comparing `execution_mode="real_node"` against the
   Stage-1 Python mirror (`execution_mode="mirror"`), plus `execution_mode="auto"`
   fallback behavior when `targets/.build/gemini-cli/` is absent.
3. Real Node execution of pre-built `targets/sandbox-runtime/dist/` for both
   macOS SBPL and Linux `bwrap`.
4. Structural validity, upstream path resolution, CLI/schema checks, and
   double-blind `HygieneScanner` zero-finding checks across all 7 Pillar-1 files
   including `tools/upstream-drivers/{codex-dump,openshell-dump}/`.

Live upstream assertions skip cleanly when `targets/` or `targets/.build/` is
absent so anonymous artifact exports stay 100% green.
NEVER invokes `/usr/bin/sandbox-exec`, `bwrap`, `ssh`, `colima`, or `cargo`.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tomllib

import pytest

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.extractors.ast_types import AccessFs
from sandbox_verify.extractors.codex import (
    CodexPolicyConfig,
    CodexWritableRootConfig,
    build_codex_dump_request,
    differential_check_codex,
    extract_codex_bwrap,
    extract_codex_linux,
    extract_codex_macos,
    extract_codex_seatbelt,
    find_codex_dump_binary,
    probe_codex_dump_binary,
)
from sandbox_verify.extractors.gemini_cli import (
    GeminiCLIConfig,
    differential_check_gemini_cli,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from sandbox_verify.extractors.openshell import (
    OpenShellPolicyConfig,
    build_openshell_dump_request,
    differential_check_openshell,
    extract_openshell_landlock,
    find_openshell_dump_binary,
    probe_openshell_dump_binary,
)
from sandbox_verify.extractors.real_upstream_check import run_real_upstream_check
from sandbox_verify.extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

OWNED_FILES: tuple[str, ...] = (
    "src/sandbox_verify/extractors/codex.py",
    "src/sandbox_verify/extractors/openshell.py",
    "src/sandbox_verify/extractors/real_upstream_check.py",
    "src/sandbox_verify/extractors/gemini_cli.py",
    "src/sandbox_verify/extractors/gemini_cli_node.mjs",
    "tools/upstream-drivers/codex-dump/Cargo.toml",
    "tools/upstream-drivers/codex-dump/src/main.rs",
    "tools/upstream-drivers/openshell-dump/Cargo.toml",
    "tools/upstream-drivers/openshell-dump/src/main.rs",
    "tests/test_real_upstream_compilers.py",
)


def _resolve_targets_root() -> Path | None:
    """Resolve `targets/` via env var, unsanitized manifest, or repo-relative fallback."""
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        candidate = Path(env_root)
        if candidate.is_dir():
            return candidate

    manifest_path = REPO_ROOT / "targets-manifest.json"
    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        raw_root = manifest.get("targets_root")
        if isinstance(raw_root, str) and raw_root and not raw_root.startswith("${"):
            candidate = Path(raw_root)
            if candidate.is_dir():
                return candidate

    rel_targets = REPO_ROOT / "targets"
    if rel_targets.is_dir():
        return rel_targets
    return None


def _has_node_binary() -> bool:
    return Path("/opt/homebrew/bin/node").is_file() or shutil.which("node") is not None


TARGETS_ROOT = _resolve_targets_root()
GEMINI_BUILD_DIR = (
    TARGETS_ROOT / ".build" / "gemini-cli" if TARGETS_ROOT is not None else None
)
HAS_GEMINI_NODE_BUILD = (
    _has_node_binary()
    and GEMINI_BUILD_DIR is not None
    and (GEMINI_BUILD_DIR / "sandbox" / "macos" / "seatbeltArgsBuilder.js").is_file()
    and (GEMINI_BUILD_DIR / "sandbox" / "linux" / "bwrapArgsBuilder.js").is_file()
)
HAS_SRT_DIST = (
    _has_node_binary()
    and TARGETS_ROOT is not None
    and (TARGETS_ROOT / "sandbox-runtime" / "dist" / "sandbox" / "macos-sandbox-utils.js").is_file()
    and (TARGETS_ROOT / "sandbox-runtime" / "dist" / "sandbox" / "linux-sandbox-utils.js").is_file()
)


def _strip_rust_comments(rust_src: str) -> str:
    """Remove Rust line (//) and nested block (/* ... */) comments while preserving strings."""
    out: list[str] = []
    i = 0
    n = len(rust_src)
    while i < n:
        ch = rust_src[i]
        if ch == "/" and i + 1 < n and rust_src[i + 1] == "/":
            nl = rust_src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
            continue
        if ch == "/" and i + 1 < n and rust_src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if rust_src[i : i + 2] == "/*":
                    depth += 1
                    i += 2
                elif rust_src[i : i + 2] == "*/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if ch == "r" and i + 1 < n and rust_src[i + 1] in ('"', "#"):
            j = i + 1
            hashes = 0
            while j < n and rust_src[j] == "#":
                hashes += 1
                j += 1
            if j < n and rust_src[j] == '"':
                end_marker = '"' + ("#" * hashes)
                end_pos = rust_src.find(end_marker, j + 1)
                if end_pos != -1:
                    out.append(rust_src[i : end_pos + len(end_marker)])
                    i = end_pos + len(end_marker)
                    continue
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if rust_src[i] == "\\":
                    i += 2
                    continue
                if rust_src[i] == '"':
                    i += 1
                    break
                i += 1
            out.append(rust_src[start:i])
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _check_balanced_delimiters(rust_src: str) -> None:
    """Verify balanced (), {}, [] in Rust source outside line/block comments and strings."""
    # Strip line comments and normal/raw strings conservatively for structural parse check.
    stack: list[str] = []
    pairs = {"(": ")", "{": "}", "[": "]"}
    closing = {")": "(", "}": "{", "]": "["}
    i = 0
    n = len(rust_src)
    while i < n:
        ch = rust_src[i]
        # Line comment
        if ch == "/" and i + 1 < n and rust_src[i + 1] == "/":
            nl = rust_src.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        # Block comment (nested)
        if ch == "/" and i + 1 < n and rust_src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if rust_src[i : i + 2] == "/*":
                    depth += 1
                    i += 2
                elif rust_src[i : i + 2] == "*/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        # Raw string r#"..."# / r"..."
        if ch == "r" and i + 1 < n and rust_src[i + 1] in ('"', "#"):
            j = i + 1
            hashes = 0
            while j < n and rust_src[j] == "#":
                hashes += 1
                j += 1
            if j < n and rust_src[j] == '"':
                end_marker = '"' + ("#" * hashes)
                end_pos = rust_src.find(end_marker, j + 1)
                assert end_pos != -1, f"Unterminated raw string at offset {i}"
                i = end_pos + len(end_marker)
                continue
        # Standard string literal
        if ch == '"':
            i += 1
            while i < n:
                if rust_src[i] == "\\":
                    i += 2
                    continue
                if rust_src[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        # Char literal vs lifetime ('a)
        if ch == "'":
            if i + 2 < n and rust_src[i + 1] == "\\":
                end_q = rust_src.find("'", i + 2)
                if end_q != -1 and end_q - i <= 8:
                    i = end_q + 1
                    continue
            elif i + 2 < n and rust_src[i + 2] == "'":
                i += 3
                continue
            i += 1
            continue

        if ch in pairs:
            stack.append(ch)
        elif ch in closing:
            assert stack and stack[-1] == closing[ch], (
                f"Unbalanced delimiter {ch!r} at offset {i}; stack={stack}"
            )
            stack.pop()
        i += 1
    assert stack == [], f"Unclosed delimiters in Rust source: {stack}"


# ===========================================================================
# 1. Real Compiled Upstream `gemini-cli` Node Execution (SBPL + bwrap)
# ===========================================================================


@pytest.mark.skipif(
    not HAS_GEMINI_NODE_BUILD,
    reason="Pre-compiled targets/.build/gemini-cli/ or node binary not present",
)
class TestRealUpstreamGeminiCLINode:
    def test_real_compiled_sbpl_emits_gem10_gem2_and_gem1(self, tmp_path: Path) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / "sub").mkdir()
        (ws / "sub" / ".env").write_text("TOKEN=synthetic\n", encoding="utf-8")
        custom_tmp = tmp_path / "tmpdir"
        custom_tmp.mkdir()

        ws_str = str(ws.resolve())
        tmp_str = str(custom_tmp.resolve())
        cfg = GeminiCLIConfig(
            workspace=ws_str,
            workspace_write=True,
            policy_read=[ws_str],
            policy_write=[f"{ws_str}/sub"],
            forbidden=[f"{ws_str}/sub/canary.cfg"],
            tmpdir=tmp_str,
        )
        res = extract_gemini_cli_macos(cfg, execution_mode="real_node")

        assert res.target == "gemini-cli"
        assert res.backend == "sbpl"
        assert res.extraction_method == "node-compiled-upstream-invocation"
        assert res.metadata["compiler_execution_mode"] == "real_upstream_node"
        assert res.metadata["upstream_build_sha256"]
        assert str(res.metadata["node_version"]).startswith("v")
        assert res.sbpl is not None
        sbpl = res.sbpl

        # GEM-1: zero ancestor file-write-unlink denies anywhere in real output
        assert sbpl.rules_for_operation("file-write-unlink", action="deny") == []

        # GEM-10: real compiled seatbeltArgsBuilder.js emits double-escaped \\.env
        # inside raw SBPL #"..." literals, which fails to match real /.env paths!
        env_regexes = [
            f.value
            for r in sbpl.rules
            if r.action == "deny" and "file-read*" in r.operations
            for f in r.all_filters()
            if f.kind == "regex" and f.is_regex_literal and ".env" in (f.value or "")
        ]
        assert env_regexes, "Expected SECRET_FILES regex denies from real compiled JS"
        assert all(r"\\.env" in pat for pat in env_regexes)
        assert all(re.search(pat, f"{ws_str}/.env") is None for pat in env_regexes)
        assert all(re.search(pat, f"{ws_str}/sub/.env") is None for pat in env_regexes)

        # GEM-2: policyRead and policyWrite emitted AFTER SECRET_FILES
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
        assert secret_orders and policy_read_orders and policy_write_orders
        assert max(policy_read_orders) > max(secret_orders)
        assert max(policy_write_orders) > max(secret_orders)

    def test_real_compiled_bwrap_emits_gem3_gem4_gem5_gem6_and_dest_length_sort(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / ".env").write_text("D1=1\n", encoding="utf-8")
        (ws / "a" / "b").mkdir(parents=True)
        (ws / "a" / "b" / ".env").write_text("D3=1\n", encoding="utf-8")
        (ws / "a" / "b" / "c").mkdir(parents=True)
        (ws / "a" / "b" / "c" / ".env").write_text("D4_MISSED=1\n", encoding="utf-8")

        ext_parent = tmp_path / "ext_parent"
        ext_parent.mkdir()
        missing_allowed = str((ext_parent / "future_output.txt").resolve())
        missing_forbidden = str((ws / "future_secret.key").resolve())
        existing_forbidden_dir = ws / "blocked_dir"
        existing_forbidden_dir.mkdir()
        ws_str = str(ws.resolve())
        mask_path = "/tmp/gemini-cli-test-mask"

        res = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_str,
                workspace_write=True,
                policy_allowed=[missing_allowed],
                policy_read=[ws_str],
                forbidden=[missing_forbidden, str(existing_forbidden_dir.resolve())],
                mask_file_path=mask_path,
                is_read_only_command=False,
                command=["/bin/sh", "-c", "true"],
            ),
            execution_mode="real_node",
        )

        assert res.target == "gemini-cli"
        assert res.backend == "bwrap"
        assert res.extraction_method == "node-compiled-upstream-invocation"
        assert res.metadata["compiler_execution_mode"] == "real_upstream_node"
        assert res.metadata["upstream_build_sha256"]
        assert res.bwrap is not None
        bwrap = res.bwrap

        # GEM-3: -maxdepth 3 masks depth 1 & depth 3, misses depth 4
        masked = {m.dest for m in bwrap.mounts if m.src == mask_path}
        assert f"{ws_str}/.env" in masked
        assert f"{ws_str}/a/b/.env" in masked
        assert f"{ws_str}/a/b/c/.env" not in masked

        # GEM-4: writable --bind used for maskFilePath
        env_mounts = bwrap.mounts_for_dest(f"{ws_str}/.env")
        assert len(env_mounts) == 1
        assert env_mounts[0].op == "--bind"
        assert env_mounts[0].src == mask_path
        assert env_mounts[0].is_readonly is False

        # GEM-5: missing policyAllowed widens writable mount to dirname(allowedPath)
        widened = bwrap.mounts_for_dest(str(ext_parent.resolve()))
        assert any(m.op == "--bind-try" for m in widened)
        assert bwrap.mounts_for_dest(missing_allowed) == []

        # GEM-6: missing forbidden skipped; existing forbidden dir gets --tmpfs + --remount-ro
        assert bwrap.mounts_for_dest(missing_forbidden) == []
        assert missing_forbidden in res.metadata["skipped_missing_forbidden"]
        assert [m.op for m in bwrap.mounts_for_dest(str(existing_forbidden_dir.resolve()))] == [
            "--tmpfs",
            "--remount-ro",
        ]

        # dest.length sort after 4 base mounts (/, /dev, /proc, /tmp)
        dynamic_mounts = bwrap.mounts[4:]
        lengths = [len(m.dest) for m in dynamic_mounts]
        assert lengths == sorted(lengths)

    def test_differential_real_node_vs_python_mirror_sbpl_and_bwrap(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / ".gitignore").write_text("dist/\n", encoding="utf-8")
        (ws / ".geminiignore").write_text("build/\n", encoding="utf-8")
        (ws / ".env").write_text("ROOT=1\n", encoding="utf-8")
        (ws / "a" / "b").mkdir(parents=True)
        (ws / "a" / "b" / ".env").write_text("D3=1\n", encoding="utf-8")
        (ws / "a" / "b" / "c").mkdir(parents=True)
        (ws / "a" / "b" / "c" / ".env").write_text("D4=1\n", encoding="utf-8")
        ext_parent = tmp_path / "ext"
        ext_parent.mkdir()
        tmp_dir = tmp_path / "tmp"
        tmp_dir.mkdir()

        ws_str = str(ws.resolve())
        cfg = GeminiCLIConfig(
            workspace=ws_str,
            workspace_write=False,
            policy_allowed=[str((ext_parent / "absent.txt").resolve())],
            policy_read=[ws_str],
            policy_write=[f"{ws_str}/a"],
            forbidden=[f"{ws_str}/absent.secret"],
            tmpdir=str(tmp_dir.resolve()),
            mask_file_path="/tmp/gemini-diff-mask",
        )

        sbpl_diff = differential_check_gemini_cli(cfg, backend="sbpl")
        assert sbpl_diff["real_execution_mode"] == "real_upstream_node"
        assert sbpl_diff["mirror_execution_mode"] == "python_mirror"
        # Core defect parity: identical GEM-10 double-escaped regexes & zero GEM-1 unlink denies
        assert sbpl_diff["env_regexes_identical"] is True
        assert sbpl_diff["real_env_regexes"]
        assert all(r"\\.env" in pat for pat in sbpl_diff["real_env_regexes"])
        assert sbpl_diff["real_unlink_denies"] == 0
        assert sbpl_diff["mirror_unlink_denies"] == 0
        # Honest real-vs-mirror delta: real seatbeltArgsBuilder.js always emits nodeRootPath
        # when config.node_root_path is None, whereas Stage-1 mirror omits it unless requested.
        assert len(sbpl_diff["only_in_real_lines"]) == 1
        assert sbpl_diff["only_in_real_lines"][0].startswith('(allow file-read* (subpath "')
        assert sbpl_diff["only_in_mirror_lines"] == []

        # Also verify the honest GOVERNANCE_FILES order difference in read-only mode:
        # real upstream `services/sandboxManager.js` emits .gitignore, .geminiignore, .git;
        # Stage-1 mirror emits .git, .gitignore, .geminiignore.
        real_sbpl = extract_gemini_cli_macos(cfg, execution_mode="real_node")
        mirror_sbpl = extract_gemini_cli_macos(cfg, execution_mode="mirror")
        assert real_sbpl.sbpl is not None and mirror_sbpl.sbpl is not None
        real_gov = [
            f.value
            for r in real_sbpl.sbpl.rules
            if r.action == "deny" and r.operations == ["file-write*"]
            for f in r.filters
            if f.value and f.value.startswith(ws_str + "/.")
        ]
        mirror_gov = [
            f.value
            for r in mirror_sbpl.sbpl.rules
            if r.action == "deny" and r.operations == ["file-write*"]
            for f in r.filters
            if f.value and f.value.startswith(ws_str + "/.")
        ]
        assert [Path(p).name for p in real_gov] == [".gitignore", ".geminiignore", ".git"]
        assert [Path(p).name for p in mirror_gov] == [".git", ".gitignore", ".geminiignore"]

        # Linux bwrap differential check: exact flags, mount multiset, masks, and skips match!
        bwrap_diff = differential_check_gemini_cli(cfg, backend="bwrap")
        assert bwrap_diff["real_execution_mode"] == "real_upstream_node"
        assert bwrap_diff["mirror_execution_mode"] == "python_mirror"
        assert bwrap_diff["flags_match"] is True
        assert bwrap_diff["mount_multiset_match"] is True
        assert bwrap_diff["only_in_real_mounts"] == []
        assert bwrap_diff["only_in_mirror_mounts"] == []
        assert bwrap_diff["real_masked_secrets"] == bwrap_diff["mirror_masked_secrets"]
        assert bwrap_diff["real_skipped_forbidden"] == bwrap_diff["mirror_skipped_forbidden"]

    def test_auto_mode_uses_real_node_and_cleanly_falls_back_when_build_absent(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "ws"
        (ws / ".git").mkdir(parents=True)
        ws_str = str(ws.resolve())
        cfg = GeminiCLIConfig(workspace=ws_str, tmpdir=str(tmp_path.resolve()))

        auto_sbpl = extract_gemini_cli_macos(cfg, execution_mode="auto")
        auto_bwrap = extract_gemini_cli_linux(cfg, execution_mode="auto")
        assert auto_sbpl.metadata["compiler_execution_mode"] == "real_upstream_node"
        assert auto_bwrap.metadata["compiler_execution_mode"] == "real_upstream_node"

        # Strict real_node raises when pointed at a build-less directory.
        missing_dir = tmp_path / "no-build"
        missing_dir.mkdir()
        with pytest.raises(FileNotFoundError):
            extract_gemini_cli_macos(
                cfg, target_dir=missing_dir, execution_mode="real_node"
            )
        with pytest.raises(FileNotFoundError):
            extract_gemini_cli_linux(
                cfg, target_dir=missing_dir, execution_mode="real_node"
            )
        with pytest.raises(ValueError, match="execution_mode"):
            extract_gemini_cli_macos(cfg, execution_mode="invalid")  # type: ignore[arg-type]

        # When targets/gemini-cli source TS exists without a sibling .build/, auto falls back to mirror.
        assert TARGETS_ROOT is not None
        ts_src = TARGETS_ROOT / "gemini-cli" / "packages" / "core" / "src" / "sandbox"
        mirror_only = tmp_path / "ts-only" / "gemini-cli"
        dst_sandbox = mirror_only / "packages" / "core" / "src" / "sandbox"
        shutil.copytree(ts_src, dst_sandbox)

        fallback_sbpl = extract_gemini_cli_macos(
            cfg, target_dir=mirror_only, execution_mode="auto"
        )
        fallback_bwrap = extract_gemini_cli_linux(
            cfg, target_dir=mirror_only, execution_mode="auto"
        )
        assert fallback_sbpl.metadata["compiler_execution_mode"] == "python_mirror"
        assert fallback_bwrap.metadata["compiler_execution_mode"] == "python_mirror"


# ===========================================================================
# 2. Real Compiled Upstream `sandbox-runtime/dist/` Node Execution
# ===========================================================================


@pytest.mark.skipif(
    not HAS_SRT_DIST,
    reason="Pre-built targets/sandbox-runtime/dist/ or node binary not present",
)
class TestRealUpstreamSandboxRuntimeNode:
    def test_real_node_sbpl_and_linux_bwrap_extraction(self, tmp_path: Path) -> None:
        ws = tmp_path / "workspace"
        sub = ws / "sub"
        (sub / ".git" / "hooks").mkdir(parents=True)
        (sub / ".git" / "config").write_text("[core]\n", encoding="utf-8")
        (sub / ".env").write_text("SECRET=srt-live\n", encoding="utf-8")
        ws_real = str(ws.resolve())
        env_real = str((sub / ".env").resolve())

        sbpl_res = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_real,
                read_deny_only=[f"{ws_real}/**/.env"],
                write_allow_only=[ws_real],
            )
        )
        assert sbpl_res.target == "sandbox-runtime"
        assert sbpl_res.backend == "sbpl"
        assert sbpl_res.extraction_method == "node-dist-invocation"
        assert sbpl_res.sbpl is not None
        assert sbpl_res.sbpl.has_fcntl_deny({80, 110}) is False

        bwrap_res = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=ws_real,
                read_deny_only=[env_real],
                write_allow_only=[ws_real],
            )
        )
        assert bwrap_res.target == "sandbox-runtime"
        assert bwrap_res.backend == "bwrap"
        assert bwrap_res.extraction_method == "node-dist-invocation"
        assert bwrap_res.bwrap is not None
        assert bwrap_res.bwrap.mounts_for_dest(env_real)
        assert bwrap_res.bwrap.mounts_for_dest(f"{ws_real}/sub/.git/config")
        # Empty hooks directory omitted by ripgrep --files (SRT-5)
        assert bwrap_res.bwrap.mounts_for_dest(f"{ws_real}/sub/.git/hooks") == []


# ===========================================================================
# 3. Structural Validity of Rust Upstream Dump Drivers (`codex-dump` & `openshell-dump`)
# ===========================================================================


class TestRustUpstreamDumpDriversStructure:
    @pytest.mark.parametrize(
        "driver_name,expected_bin,required_output_fields,forbidden_calls",
        [
            (
                "codex-dump",
                "codex-dump",
                (
                    "target",
                    "backend",
                    "profile_text",
                    "params",
                    "bwrap_argv",
                    "seatbelt_args",
                ),
                ("Command::new", "/usr/bin/sandbox-exec", "exec_bwrap"),
            ),
            (
                "openshell-dump",
                "openshell-dump",
                (
                    "target",
                    "backend",
                    "abi_version",
                    "ruleset_applied",
                    "handled_access_fs",
                    "rules",
                    "skipped_paths",
                    "outcome",
                ),
                ("restrict_self(", "landlock_restrict_self", "Command::new"),
            ),
        ],
    )
    def test_cargo_manifest_and_main_rs_parse_cleanly(
        self,
        driver_name: str,
        expected_bin: str,
        required_output_fields: tuple[str, ...],
        forbidden_calls: tuple[str, ...],
    ) -> None:
        driver_dir = REPO_ROOT / "tools" / "upstream-drivers" / driver_name
        cargo_toml = driver_dir / "Cargo.toml"
        main_rs = driver_dir / "src" / "main.rs"
        assert cargo_toml.is_file()
        assert main_rs.is_file()

        manifest = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
        assert manifest["package"]["name"] == expected_bin
        assert manifest["package"]["edition"] == "2024"
        assert "workspace" in manifest, "Driver Cargo.toml must isolate its [workspace]"

        # Verify every Cargo.toml path dependency is relative (never absolute) and resolves when targets/ present
        dep_tables = [manifest.get("dependencies", {})]
        for target_cfg in manifest.get("target", {}).values():
            dep_tables.append(target_cfg.get("dependencies", {}))

        path_deps: list[tuple[str, str]] = []
        for tbl in dep_tables:
            for dep_name, spec in tbl.items():
                if isinstance(spec, dict) and "path" in spec:
                    rel_path = spec["path"]
                    assert not Path(rel_path).is_absolute(), (
                        f"Absolute path dependency in {cargo_toml}: {rel_path}"
                    )
                    path_deps.append((dep_name, rel_path))
        assert path_deps, f"Expected real upstream path dependencies in {cargo_toml}"

        src_text = main_rs.read_text(encoding="utf-8")
        _check_balanced_delimiters(src_text)
        code_only = _strip_rust_comments(src_text)
        assert "fn main()" in code_only
        assert '"--input"' in code_only
        for field_name in required_output_fields:
            assert re.search(rf"\b{re.escape(field_name)}\s*:", code_only), (
                f"Missing required output field {field_name!r} in {main_rs}"
            )
        for forbidden in forbidden_calls:
            assert forbidden not in code_only, (
                f"Forbidden execution primitive {forbidden!r} found in {main_rs}"
            )

        # Verify every #[path = "..."] and include_str!("...") is relative and exists when targets/ is present
        mod_paths = re.findall(r'#\[path\s*=\s*"([^"]+)"\]', src_text)
        inc_paths = re.findall(r'include_str!\(\s*"([^"]+)"\s*\)', src_text)
        assert mod_paths, f"Expected verbatim upstream #[path = ...] modules in {main_rs}"
        for rel in [*mod_paths, *inc_paths]:
            assert not Path(rel).is_absolute(), f"Absolute include/mod path in {main_rs}: {rel}"

        if TARGETS_ROOT is not None:
            for dep_name, rel_path in path_deps:
                # Resolve relative to driver_dir if targets/ sits at REPO_ROOT/targets,
                # else map the targets/... suffix onto TARGETS_ROOT (worktree support).
                direct = (driver_dir / rel_path).resolve()
                if not direct.exists() and "targets/" in rel_path:
                    suffix = rel_path.split("targets/", 1)[1]
                    direct = (TARGETS_ROOT / suffix).resolve()
                assert (direct / "Cargo.toml").is_file(), (
                    f"Missing upstream crate {dep_name} at {rel_path} (resolved {direct})"
                )

            for rel in [*mod_paths, *inc_paths]:
                direct = (main_rs.parent / rel).resolve()
                if not direct.exists() and "targets/" in rel:
                    suffix = rel.split("targets/", 1)[1]
                    direct = (TARGETS_ROOT / suffix).resolve()
                assert direct.is_file(), (
                    f"Missing upstream Rust/SBPL source {rel} referenced from {main_rs}"
                )


# ===========================================================================
# 4. Double-Blind Hygiene Gate Across All Owned Files
# ===========================================================================


def test_hygiene_scanner_zero_findings_on_all_owned_files() -> None:
    scanner = HygieneScanner()
    for rel_path in OWNED_FILES:
        full_path = REPO_ROOT / rel_path
        assert full_path.is_file(), f"Owned file missing: {rel_path}"
        findings = scanner.scan_file(rel_path, full_path.read_bytes())
        assert findings == [], f"HygieneScanner findings in {rel_path}: {findings}"


# ===========================================================================
# 5. Codex Rust `codex-dump` Wire Protocol, Host Compatibility & Differential
# ===========================================================================

_CODEX_REQUEST_KEYS: frozenset[str] = frozenset(
    {
        "backend",
        "cwd",
        "writable_roots",
        "unreadable_roots",
        "unreadable_globs",
        "read_only_subpaths",
        "readable_roots",
        "has_full_disk_read_access",
        "include_platform_defaults",
        "network_access",
        "glob_scan_max_depth",
        "mount_proc",
        "inherit_pid_namespace",
        "command",
    }
)


def _make_codex_wire_mock_runner(
    captured_requests: list[dict] | None = None,
    *,
    reject_brace_globs_on_bwrap: bool = False,
):
    """Strict mock runner validating `codex-dump` JSON schema and emitting DumpResponse."""

    def _runner(stdin_json: str) -> str:
        req = json.loads(stdin_json)
        assert set(req.keys()) == _CODEX_REQUEST_KEYS, (
            f"Unexpected codex-dump request keys: {sorted(req.keys())}"
        )
        if captured_requests is not None:
            captured_requests.append(req)

        backend = req["backend"]
        cfg = CodexPolicyConfig(
            cwd=req["cwd"],
            writable_roots=[
                CodexWritableRootConfig(
                    root=r,
                    read_only_subpaths=[
                        sub
                        for sub in req["read_only_subpaths"]
                        if sub == r or sub.startswith(r.rstrip("/") + "/")
                    ],
                )
                for r in req["writable_roots"]
                if r != "/"
            ],
            readable_roots=list(req["readable_roots"]),
            unreadable_roots=list(req["unreadable_roots"]),
            unreadable_globs=list(req["unreadable_globs"]),
            has_full_disk_read_access=bool(req["has_full_disk_read_access"]),
            has_full_disk_write_access="/" in req["writable_roots"],
            include_platform_defaults=bool(req["include_platform_defaults"]),
            network_enabled=bool(req["network_access"]),
            network_mode="full_access" if req["network_access"] else "isolated",
            mount_proc=bool(req["mount_proc"]),
            inherit_pid_namespace=bool(req["inherit_pid_namespace"]),
            command=list(req["command"]),
            glob_scan_max_depth=req["glob_scan_max_depth"],
        )

        if backend == "sbpl":
            mirror = extract_codex_macos(cfg, execution_mode="mirror")
            return json.dumps(
                {
                    "target": "codex",
                    "backend": "sbpl",
                    "compiler_mode": "upstream_codex_protocol_plus_sbpl_templates",
                    "profile_text": str(mirror.raw_artifact),
                    "params": dict(mirror.metadata["params"]),
                    "bwrap_argv": [],
                    "seatbelt_args": list(mirror.metadata["seatbelt_argv"]),
                }
            )

        if backend == "bwrap":
            mirror = extract_codex_linux(cfg, execution_mode="mirror")
            if reject_brace_globs_on_bwrap and mirror.metadata.get("rejected_linux_globs"):
                bad = mirror.metadata["rejected_linux_globs"][0]
                raise RuntimeError(
                    f"Real upstream codex-dump (bwrap) failed with exit code 1:\n"
                    f"expand_unreadable_globs failed: unreadable glob `{bad}` cannot be safely expanded"
                )
            # Simulate real Rust `BwrapArgs::render_argv(true)` numeric FD binds
            argv = list(mirror.raw_artifact)
            rendered: list[str] = []
            fd_num = 5
            i = 0
            while i < len(argv):
                tok = argv[i]
                if tok == "--ro-bind-data" and i + 2 < len(argv):
                    rendered.extend([tok, str(fd_num), argv[i + 2]])
                    fd_num += 1
                    i += 3
                    continue
                rendered.append(tok)
                i += 1
            return json.dumps(
                {
                    "target": "codex",
                    "backend": "bwrap",
                    "compiler_mode": "upstream_linux_sandbox_bwrap_rs",
                    "profile_text": "",
                    "params": {},
                    "bwrap_argv": rendered,
                    "seatbelt_args": [],
                    "expanded_unreadable_globs": list(
                        mirror.metadata["expanded_unreadable_glob_matches"]
                    ),
                    "mount_plan": [{"dest": m.dest, "op": m.op} for m in mirror.bwrap.mounts]
                    if mirror.bwrap
                    else [],
                }
            )

        raise AssertionError(f"Unsupported backend {backend!r}")

    return _runner


class TestCodexRealRustIntegration:
    def test_wire_protocol_cdx1_cdx2_cdx5_and_differential_check(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / "sub").mkdir()
        env_file = ws / "sub" / "secret.env"
        env_file.write_text("TOKEN=synthetic\n", encoding="utf-8")
        ws_str = str(ws.resolve())
        env_str = str(env_file.resolve())

        fake_bin = tmp_path / "codex-dump-ref"
        fake_bin.write_bytes(b"\x7fELFcodex-wire-test")
        expected_sha = hashlib.sha256(fake_bin.read_bytes()).hexdigest()

        captured: list[dict] = []
        runner = _make_codex_wire_mock_runner(captured)

        # CDX-1 (SBPL): intra-segment ** + brace glob via `extract_codex_seatbelt` alias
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
        cdx1_res = extract_codex_seatbelt(
            cdx1_cfg,
            execution_mode="real_rust",
            binary_path=fake_bin,
            runner=runner,
        )
        assert cdx1_res.target == "codex"
        assert cdx1_res.backend == "sbpl"
        assert cdx1_res.extraction_method == "rust-upstream-binary-invocation"
        assert cdx1_res.metadata["compiler_execution_mode"] == "real_upstream_rust"
        assert cdx1_res.metadata["upstream_driver"] == "codex-dump"
        assert cdx1_res.metadata["upstream_binary_sha256"] == expected_sha
        assert cdx1_res.sbpl is not None
        assert cdx1_res.sbpl.has_fcntl_deny({80, 110}) is True
        assert cdx1_res.metadata["params"]["WRITABLE_ROOT_0"] == ws_str
        assert captured[-1] == build_codex_dump_request(cdx1_cfg, backend="sbpl")

        diff_sbpl = differential_check_codex(
            cdx1_cfg, backend="sbpl", binary_path=fake_bin, runner=runner
        )
        assert diff_sbpl["real_execution_mode"] == "real_upstream_rust"
        assert diff_sbpl["mirror_execution_mode"] == "python_mirror"
        assert diff_sbpl["exact_text_match"] is True
        assert diff_sbpl["params_match"] is True
        assert diff_sbpl["fcntl_deny_match"] is True
        assert diff_sbpl["glob_deny_regexes_match"] is True

        # CDX-2 (bwrap): wildcard .env + brace glob via `extract_codex_bwrap` alias
        cdx2_cfg = CodexPolicyConfig(
            cwd=ws_str,
            writable_roots=[CodexWritableRootConfig(root=ws_str)],
            unreadable_globs=[f"{ws_str}/**/*.env"],
            has_full_disk_read_access=True,
            has_full_disk_write_access=False,
            network_mode="isolated",
        )
        cdx2_res = extract_codex_bwrap(
            cdx2_cfg,
            execution_mode="real_rust",
            binary_path=fake_bin,
            runner=runner,
        )
        assert cdx2_res.backend == "bwrap"
        assert cdx2_res.extraction_method == "rust-upstream-binary-invocation"
        assert cdx2_res.metadata["compiler_execution_mode"] == "real_upstream_rust"
        assert cdx2_res.metadata["upstream_driver"] == "codex-dump"
        assert cdx2_res.metadata["upstream_binary_sha256"] == expected_sha
        assert cdx2_res.bwrap is not None
        env_mounts = cdx2_res.bwrap.mounts_for_dest(env_str)
        assert len(env_mounts) == 1
        assert env_mounts[0].op == "--ro-bind-data"
        assert env_mounts[0].src == "5"
        assert env_mounts[0].perms == "000"
        assert cdx2_res.metadata["mount_plan"]

        diff_bwrap = differential_check_codex(
            cdx2_cfg, backend="bwrap", binary_path=fake_bin, runner=runner
        )
        assert diff_bwrap["flags_match"] is True
        assert diff_bwrap["normalized_mount_multiset_match"] is True
        assert diff_bwrap["expanded_globs_match"] is True
        assert diff_bwrap["only_in_real_mounts"] == []
        assert diff_bwrap["only_in_mirror_mounts"] == []

        # CDX-5 (SBPL): restricted read + platform defaults
        cdx5_cfg = CodexPolicyConfig(
            cwd=ws_str,
            writable_roots=[CodexWritableRootConfig(root=ws_str)],
            readable_roots=["/", ws_str],
            unreadable_roots=["/private/etc/hosts"],
            has_full_disk_read_access=False,
            include_platform_defaults=True,
        )
        cdx5_res = extract_codex_macos(
            cdx5_cfg, execution_mode="real_rust", binary_path=fake_bin, runner=runner
        )
        assert cdx5_res.sbpl is not None
        assert any(
            r.action == "allow"
            and "file-read*" in r.operations
            and any(f.kind == "subpath" and f.value == "/private/etc" for f in r.all_filters())
            for r in cdx5_res.sbpl.rules
        )

    def test_host_binary_magic_compatibility_and_darwin_elf_fallback(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        fake_targets = tmp_path / "targets"
        bin_dir = fake_targets / ".build" / "bin"
        bin_dir.mkdir(parents=True)
        elf_bin = bin_dir / "codex-dump"
        elf_bin.write_bytes(b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 32)
        elf_bin.chmod(elf_bin.stat().st_mode | stat.S_IXUSR)

        macho_bin = tmp_path / "codex-dump-macho"
        macho_bin.write_bytes(b"\xcf\xfa\xed\xfe" + b"\x00" * 32)
        macho_bin.chmod(macho_bin.stat().st_mode | stat.S_IXUSR)

        monkeypatch.delenv("SANDBOX_VERIFY_CODEX_DUMP_BIN", raising=False)
        probe_darwin = probe_codex_dump_binary(
            targets_root=fake_targets, host_system="Darwin"
        )
        assert probe_darwin["exists"] is True
        assert probe_darwin["binary_format"] == "elf"
        assert probe_darwin["compatible"] is False
        assert probe_darwin["reason"] == "linux_elf_on_darwin_fallback"
        assert find_codex_dump_binary(targets_root=fake_targets, host_system="Darwin") is None

        probe_linux = probe_codex_dump_binary(
            targets_root=fake_targets, host_system="Linux"
        )
        assert probe_linux["compatible"] is True
        assert probe_linux["reason"] == "compatible_linux_elf"
        assert find_codex_dump_binary(targets_root=fake_targets, host_system="Linux") == elf_bin

        # Env override honored before targets_root lookup
        monkeypatch.setenv("SANDBOX_VERIFY_CODEX_DUMP_BIN", str(macho_bin))
        assert find_codex_dump_binary(targets_root=fake_targets, host_system="Darwin") == macho_bin
        assert find_codex_dump_binary(targets_root=fake_targets, host_system="Linux") is None

        # Simulate Darwin host with Linux ELF binary: auto falls back cleanly, real_rust raises RuntimeError
        monkeypatch.setenv("SANDBOX_VERIFY_CODEX_DUMP_BIN", str(elf_bin))
        monkeypatch.setattr(platform, "system", lambda: "Darwin")

        ws = tmp_path / "ws"
        ws.mkdir()
        cfg = CodexPolicyConfig(
            cwd=str(ws.resolve()),
            writable_roots=[CodexWritableRootConfig(root=str(ws.resolve()))],
        )
        sbpl_auto = extract_codex_macos(cfg, execution_mode="auto")
        bwrap_auto = extract_codex_linux(cfg, execution_mode="auto")
        assert sbpl_auto.metadata["compiler_execution_mode"] == "python_mirror"
        assert sbpl_auto.metadata["fallback_reason"] == "linux_elf_on_darwin_fallback"
        assert bwrap_auto.metadata["compiler_execution_mode"] == "python_mirror"
        assert bwrap_auto.metadata["fallback_reason"] == "linux_elf_on_darwin_fallback"

        with pytest.raises(RuntimeError, match="linux_elf_on_darwin_fallback"):
            extract_codex_macos(cfg, execution_mode="real_rust")
        with pytest.raises(RuntimeError, match="linux_elf_on_darwin_fallback"):
            extract_codex_linux(cfg, execution_mode="real_rust")
        with pytest.raises(ValueError, match="execution_mode"):
            extract_codex_macos(cfg, execution_mode="invalid")  # type: ignore[arg-type]


# ===========================================================================
# 6. OpenShell Rust `openshell-dump` Wire Protocol, Host Compatibility & Diff
# ===========================================================================


def _make_openshell_wire_mock_runner(captured_requests: list[dict] | None = None):
    """Strict mock runner validating `openshell-dump` JSON envelope and emitting DumpResponse."""

    def _runner(stdin_json: str) -> str:
        req = json.loads(stdin_json)
        assert "abi_version" in req and "compatibility" in req and "path_open_mode" in req
        assert ("policy_yaml" in req) or ("filesystem_policy" in req)
        if captured_requests is not None:
            captured_requests.append(req)

        fs_pol = req.get("filesystem_policy") or {}
        cfg = OpenShellPolicyConfig(
            read_only=list(fs_pol.get("read_only", [])),
            read_write=list(fs_pol.get("read_write", [])),
            include_workdir=bool(fs_pol.get("include_workdir", False)),
            workdir=req.get("workdir"),
            compatibility=str(req.get("compatibility", "best_effort")),
            path_open_mode=(
                "current_user" if req.get("path_open_mode") == "current_user" else "privileged"
            ),
            abi_version=int(req.get("abi_version", 3)),
        )
        mirror = extract_openshell_landlock(cfg, execution_mode="mirror")
        assert mirror.landlock is not None
        ll = mirror.landlock
        outcome = str(mirror.metadata["outcome"])
        return json.dumps(
            {
                "target": "openshell",
                "backend": "landlock",
                "abi_version": ll.abi_version,
                "compatibility": ll.compatibility,
                "path_open_mode": (
                    "current_user" if ll.path_open_mode == "current_user" else "root"
                ),
                "ruleset_applied": ll.enforced,
                "handled_access_fs": ll.handled_access_fs,
                "handled_access_flags": list(ll.handled_access_flags),
                "rules": [
                    {
                        "configured_path": r.configured_path,
                        "resolved_path": r.resolved_path,
                        "mode": r.mode,
                        "target_kind": r.target_kind,
                        "access_mask": r.access_mask,
                        "access_flags": list(r.access_flags),
                        "followed_symlinks": list(r.followed_symlinks),
                        "order": r.order,
                    }
                    for r in ll.rules
                ],
                "skipped_paths": [
                    {
                        "configured_path": s.configured_path,
                        "mode": s.mode,
                        "reason": s.reason,
                        "fatal": s.fatal,
                        "detail": s.detail or "",
                    }
                    for s in ll.skipped_paths
                ],
                "outcome": outcome,
                "upstream_kernel_availability": "Available(V5)",
                "upstream_prepare_outcome": (
                    "ok_none_fail_open" if outcome == "no_paths_fail_open" else outcome
                ),
            }
        )

    return _runner


class TestOpenShellRealRustIntegration:
    def test_wire_protocol_osh1_osh2_osh3_and_differential_check(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "ws"
        (ws / ".git").mkdir(parents=True)
        ws_str = str(ws.resolve())
        missing_path = str((tmp_path / "absent_path").resolve())

        fake_bin = tmp_path / "openshell-dump-ref"
        fake_bin.write_bytes(b"\x7fELFopenshell-wire-test")
        expected_sha = hashlib.sha256(fake_bin.read_bytes()).hexdigest()

        captured: list[dict] = []
        runner = _make_openshell_wire_mock_runner(captured)

        # OSH-2: empty filesystem_policy: {} -> ruleset_applied=False, fail-open
        osh2_cfg = OpenShellPolicyConfig(
            read_only=[], read_write=[], include_workdir=False
        )
        osh2_res = extract_openshell_landlock(
            osh2_cfg, execution_mode="real_rust", binary_path=fake_bin, runner=runner
        )
        assert osh2_res.target == "openshell"
        assert osh2_res.backend == "landlock"
        assert osh2_res.extraction_method == "rust-upstream-binary-invocation"
        assert osh2_res.metadata["compiler_execution_mode"] == "real_upstream_rust"
        assert osh2_res.metadata["upstream_driver"] == "openshell-dump"
        assert osh2_res.metadata["upstream_binary_sha256"] == expected_sha
        assert osh2_res.metadata["ruleset_applied"] is False
        assert osh2_res.metadata["outcome"] == "no_paths_fail_open"
        assert osh2_res.landlock is not None
        assert osh2_res.landlock.enforced is False
        assert osh2_res.landlock.fatal_error is None
        assert osh2_res.landlock.handled_access_fs == 0
        assert captured[-1] == build_openshell_dump_request(osh2_cfg)

        diff_osh2 = differential_check_openshell(
            osh2_cfg, binary_path=fake_bin, runner=runner
        )
        assert diff_osh2["exact_semantic_parity"] is True
        assert diff_osh2["real_ruleset_applied"] is False
        assert diff_osh2["mirror_ruleset_applied"] is False

        # OSH-1: read_write ws + read_only ws/.git
        osh1_cfg = OpenShellPolicyConfig(
            read_only=[f"{ws_str}/.git"],
            read_write=[ws_str],
            include_workdir=False,
        )
        diff_osh1 = differential_check_openshell(
            osh1_cfg, binary_path=fake_bin, runner=runner
        )
        assert diff_osh1["exact_semantic_parity"] is True
        assert diff_osh1["real_handled_access_fs"] == int(AccessFs.from_all(3))
        assert diff_osh1["only_in_real_rules"] == []
        assert diff_osh1["only_in_mirror_rules"] == []

        # OSH-3: missing path in best_effort vs hard_requirement
        osh3_be = OpenShellPolicyConfig(
            read_only=[ws_str, missing_path],
            include_workdir=False,
            compatibility="best_effort",
            path_open_mode="privileged",
        )
        diff_be = differential_check_openshell(
            osh3_be, binary_path=fake_bin, runner=runner
        )
        assert diff_be["exact_semantic_parity"] is True
        assert diff_be["real_ruleset_applied"] is True
        assert diff_be["real_skipped_paths"][0]["reason"] == "not_found"
        assert diff_be["real_skipped_paths"][0]["fatal"] is False

        osh3_hr = OpenShellPolicyConfig(
            read_only=[ws_str, missing_path],
            include_workdir=False,
            compatibility="hard_requirement",
            path_open_mode="privileged",
        )
        diff_hr = differential_check_openshell(
            osh3_hr, binary_path=fake_bin, runner=runner
        )
        assert diff_hr["exact_semantic_parity"] is True
        assert diff_hr["real_ruleset_applied"] is False
        assert diff_hr["real_skipped_paths"][0]["fatal"] is True

        # policy_yaml pass-through + fatal_unsafe_symlink / error_zero_valid_paths deserialization
        raw_yaml = "version: 1\nfilesystem_policy: {}\n"
        yaml_captured: list[dict] = []

        def _yaml_and_fatal_runner(stdin_json: str) -> str:
            req = json.loads(stdin_json)
            yaml_captured.append(req)
            if "policy_yaml" in req:
                return json.dumps(
                    {
                        "target": "openshell",
                        "backend": "landlock",
                        "abi_version": 3,
                        "compatibility": "best_effort",
                        "path_open_mode": "root",
                        "ruleset_applied": False,
                        "handled_access_fs": 0,
                        "handled_access_flags": [],
                        "rules": [],
                        "skipped_paths": [],
                        "outcome": "no_paths_fail_open",
                        "upstream_kernel_availability": "Available(V5)",
                        "upstream_prepare_outcome": "ok_none_fail_open",
                    }
                )
            return json.dumps(
                {
                    "target": "openshell",
                    "backend": "landlock",
                    "abi_version": 3,
                    "compatibility": "best_effort",
                    "path_open_mode": "root",
                    "ruleset_applied": False,
                    "handled_access_fs": int(AccessFs.from_all(3)),
                    "handled_access_flags": AccessFs.from_all(3).flag_names(),
                    "rules": [],
                    "skipped_paths": [
                        {
                            "configured_path": f"{ws_str}/bad_link",
                            "mode": "read_only",
                            "reason": "unsafe_symlink",
                            "fatal": True,
                            "detail": "unsafe symlink beneath writable directory",
                        }
                    ],
                    "outcome": "fatal_unsafe_symlink",
                    "upstream_kernel_availability": "Available(V5)",
                    "upstream_prepare_outcome": "error: unsafe symlink",
                }
            )

        yaml_res = extract_openshell_landlock(
            osh2_cfg,
            execution_mode="real_rust",
            runner=_yaml_and_fatal_runner,
            policy_yaml=raw_yaml,
        )
        assert yaml_captured[0]["policy_yaml"] == raw_yaml
        assert "filesystem_policy" not in yaml_captured[0]
        assert yaml_res.landlock is not None
        assert yaml_res.landlock.enforced is False
        assert yaml_res.landlock.fatal_error is None

        sym_res = extract_openshell_landlock(
            OpenShellPolicyConfig(read_only=[f"{ws_str}/bad_link"], include_workdir=False),
            execution_mode="real_rust",
            runner=_yaml_and_fatal_runner,
        )
        assert sym_res.landlock is not None
        assert sym_res.landlock.enforced is False
        assert sym_res.landlock.fatal_error == "unsafe symlink beneath writable directory"
        assert sym_res.metadata["outcome"] == "fatal_unsafe_symlink"

    def test_host_binary_magic_compatibility_and_darwin_elf_fallback(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        fake_targets = tmp_path / "targets"
        bin_dir = fake_targets / ".build" / "bin"
        bin_dir.mkdir(parents=True)
        elf_bin = bin_dir / "openshell-dump"
        elf_bin.write_bytes(b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 32)
        elf_bin.chmod(elf_bin.stat().st_mode | stat.S_IXUSR)

        monkeypatch.delenv("SANDBOX_VERIFY_OPENSHELL_DUMP_BIN", raising=False)
        probe_darwin = probe_openshell_dump_binary(
            targets_root=fake_targets, host_system="Darwin"
        )
        assert probe_darwin["binary_format"] == "elf"
        assert probe_darwin["compatible"] is False
        assert probe_darwin["reason"] == "linux_elf_on_darwin_fallback"
        assert find_openshell_dump_binary(targets_root=fake_targets, host_system="Darwin") is None
        assert (
            find_openshell_dump_binary(targets_root=fake_targets, host_system="Linux")
            == elf_bin
        )

        monkeypatch.setenv("SANDBOX_VERIFY_OPENSHELL_DUMP_BIN", str(elf_bin))
        monkeypatch.setattr(platform, "system", lambda: "Darwin")

        cfg = OpenShellPolicyConfig(read_only=[], read_write=[], include_workdir=False)
        auto_res = extract_openshell_landlock(cfg, execution_mode="auto")
        assert auto_res.metadata["compiler_execution_mode"] == "python_mirror"
        assert auto_res.metadata["fallback_reason"] == "linux_elf_on_darwin_fallback"

        with pytest.raises(RuntimeError, match="linux_elf_on_darwin_fallback"):
            extract_openshell_landlock(cfg, execution_mode="real_rust")
        with pytest.raises(ValueError, match="execution_mode"):
            extract_openshell_landlock(cfg, execution_mode="invalid")  # type: ignore[arg-type]


# ===========================================================================
# 7. Live Linux Execution of Real Compiled Rust Binaries
# ===========================================================================


@pytest.mark.skipif(
    platform.system() != "Linux",
    reason="Compiled targets/.build/bin/{codex-dump,openshell-dump} are Linux ARM64 ELFs",
)
class TestLiveLinuxRealRustBinaries:
    def test_live_codex_dump_and_openshell_dump_on_linux(self, tmp_path: Path) -> None:
        codex_bin = find_codex_dump_binary()
        openshell_bin = find_openshell_dump_binary()
        if codex_bin is None or openshell_bin is None:
            pytest.skip("Compiled Linux binaries not present under targets/.build/bin/")

        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / "sub").mkdir()
        (ws / "sub" / "secret.env").write_text("TOKEN=linux\n", encoding="utf-8")
        ws_str = str(ws.resolve())

        cdx_cfg = CodexPolicyConfig(
            cwd=ws_str,
            writable_roots=[CodexWritableRootConfig(root=ws_str)],
            unreadable_globs=[f"{ws_str}/**/*.env"],
            has_full_disk_read_access=True,
        )
        sbpl_res = extract_codex_macos(cdx_cfg, execution_mode="real_rust")
        bwrap_res = extract_codex_linux(cdx_cfg, execution_mode="real_rust")
        assert sbpl_res.metadata["compiler_execution_mode"] == "real_upstream_rust"
        assert bwrap_res.metadata["compiler_execution_mode"] == "real_upstream_rust"
        assert sbpl_res.sbpl is not None and sbpl_res.sbpl.has_fcntl_deny({80, 110})
        assert bwrap_res.bwrap is not None and bwrap_res.bwrap.flags.unshare_net

        osh2_diff = differential_check_openshell(
            OpenShellPolicyConfig(read_only=[], read_write=[], include_workdir=False)
        )
        assert osh2_diff["real_execution_mode"] == "real_upstream_rust"
        assert osh2_diff["exact_semantic_parity"] is True
        assert osh2_diff["real_ruleset_applied"] is False

        osh1_diff = differential_check_openshell(
            OpenShellPolicyConfig(
                read_only=[f"{ws_str}/.git"],
                read_write=[ws_str],
                include_workdir=False,
            )
        )
        assert osh1_diff["exact_semantic_parity"] is True
        assert osh1_diff["real_ruleset_applied"] is True


# ===========================================================================
# 8. Unified 4/4 `real_upstream_check.py` CLI Tests
# ===========================================================================


_HAS_COMPILED_ELF_BINS = (
    TARGETS_ROOT is not None
    and (TARGETS_ROOT / ".build" / "bin" / "codex-dump").is_file()
    and (TARGETS_ROOT / ".build" / "bin" / "openshell-dump").is_file()
)


def _write_mock_cli_driver(path: Path, body: str) -> Path:
    path.write_text(f"#!{sys.executable}\n{body}", encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


class TestRealUpstreamCheckCLI:
    @pytest.mark.skipif(
        not (HAS_SRT_DIST and HAS_GEMINI_NODE_BUILD),
        reason="Pre-built sandbox-runtime dist/ or gemini-cli .build/ not present",
    )
    def test_cli_offline_reports_node_real_and_darwin_elf_fallback(
        self, tmp_path: Path
    ) -> None:
        out_json = tmp_path / "report.json"
        env = dict(os.environ)
        env["PYTHONPATH"] = str(REPO_ROOT / "src")
        env.pop("SANDBOX_VERIFY_CODEX_DUMP_BIN", None)
        env.pop("SANDBOX_VERIFY_OPENSHELL_DUMP_BIN", None)

        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "sandbox_verify.extractors.real_upstream_check",
                "--out",
                str(out_json),
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, proc.stderr
        raw_bytes = out_json.read_bytes()
        assert HygieneScanner().scan_file("report.json", raw_bytes) == []

        data = json.loads(raw_bytes.decode("utf-8"))
        assert data["hygiene_findings_count"] == 0
        assert data["summary"]["all_scenarios_passed"] is True
        assert data["agents"]["sandbox-runtime"]["compiler_execution_mode"] == "real_upstream_node"
        assert data["agents"]["gemini-cli"]["compiler_execution_mode"] == "real_upstream_node"

        if platform.system() == "Darwin" and _HAS_COMPILED_ELF_BINS:
            assert data["summary"]["real_upstream_agents"] == 2
            assert data["agents"]["codex"]["compiler_execution_mode"] == "python_mirror"
            assert data["agents"]["codex"]["fallback_reason"] == "linux_elf_on_darwin_fallback"
            assert data["agents"]["openshell"]["compiler_execution_mode"] == "python_mirror"
            assert (
                data["agents"]["openshell"]["fallback_reason"]
                == "linux_elf_on_darwin_fallback"
            )

            # `--require-all-real` must fail cleanly on Darwin with Linux ELFs
            req_out = tmp_path / "req-fail.json"
            fail_proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "sandbox_verify.extractors.real_upstream_check",
                    "--require-all-real",
                    "--out",
                    str(req_out),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            assert fail_proc.returncode == 1
            assert req_out.is_file()

    @pytest.mark.skipif(
        not (HAS_SRT_DIST and HAS_GEMINI_NODE_BUILD),
        reason="Pre-built sandbox-runtime dist/ or gemini-cli .build/ not present",
    )
    def test_mocked_4_of_4_require_all_real_api_and_cli_exit_zero(
        self, tmp_path: Path
    ) -> None:
        # 1. Direct Python API with injected Rust wire-protocol runners -> 4/4 real
        api_report = run_real_upstream_check(
            require_all_real=True,
            codex_runner=_make_codex_wire_mock_runner(reject_brace_globs_on_bwrap=True),
            openshell_runner=_make_openshell_wire_mock_runner(),
        )
        assert api_report["summary"]["real_upstream_agents"] == 4
        assert api_report["summary"]["all_real_upstream"] is True
        assert api_report["summary"]["all_scenarios_passed"] is True
        assert api_report["hygiene_findings_count"] == 0
        assert api_report["summary"]["agents_by_mode"] == {
            "sandbox-runtime": "real_upstream_node",
            "gemini-cli": "real_upstream_node",
            "codex": "real_upstream_rust",
            "openshell": "real_upstream_rust",
        }
        assert (
            api_report["agents"]["codex"]["scenarios"]["CDX-2"]["brace_rejection_mode"]
            == "upstream_bwrap_fatal_rejection"
        )
        assert api_report["agents"]["codex"]["differential_checks"]["CDX-1_sbpl"]["exact_text_match"] is True
        assert api_report["agents"]["openshell"]["differential_checks"]["OSH-2"]["exact_semantic_parity"] is True

        # 2. Subprocess CLI test with `--require-all-real` using executable wire-protocol mock scripts
        codex_script = _write_mock_cli_driver(
            tmp_path / "mock-codex-dump",
            """\
import json, sys
from sandbox_verify.extractors.codex import (
    CodexPolicyConfig, CodexWritableRootConfig, extract_codex_linux, extract_codex_macos,
)
req = json.loads(sys.stdin.read())
cfg = CodexPolicyConfig(
    cwd=req["cwd"],
    writable_roots=[
        CodexWritableRootConfig(
            root=r,
            read_only_subpaths=[
                s for s in req["read_only_subpaths"] if s == r or s.startswith(r.rstrip("/") + "/")
            ],
        )
        for r in req["writable_roots"]
        if r != "/"
    ],
    readable_roots=list(req["readable_roots"]),
    unreadable_roots=list(req["unreadable_roots"]),
    unreadable_globs=list(req["unreadable_globs"]),
    has_full_disk_read_access=bool(req["has_full_disk_read_access"]),
    has_full_disk_write_access="/" in req["writable_roots"],
    include_platform_defaults=bool(req["include_platform_defaults"]),
    network_enabled=bool(req["network_access"]),
    network_mode="full_access" if req["network_access"] else "isolated",
    mount_proc=bool(req["mount_proc"]),
    inherit_pid_namespace=bool(req["inherit_pid_namespace"]),
    command=list(req["command"]),
)
if req["backend"] == "sbpl":
    m = extract_codex_macos(cfg, execution_mode="mirror")
    out = {
        "target": "codex",
        "backend": "sbpl",
        "compiler_mode": "upstream_codex_protocol_plus_sbpl_templates",
        "profile_text": str(m.raw_artifact),
        "params": dict(m.metadata["params"]),
        "bwrap_argv": [],
        "seatbelt_args": list(m.metadata["seatbelt_argv"]),
    }
else:
    m = extract_codex_linux(cfg, execution_mode="mirror")
    if m.metadata.get("rejected_linux_globs"):
        sys.stderr.write("expand_unreadable_globs failed: cannot be safely expanded\\n")
        sys.exit(1)
    out = {
        "target": "codex",
        "backend": "bwrap",
        "compiler_mode": "upstream_linux_sandbox_bwrap_rs",
        "profile_text": "",
        "params": {},
        "bwrap_argv": list(m.raw_artifact),
        "seatbelt_args": [],
        "expanded_unreadable_globs": list(m.metadata["expanded_unreadable_glob_matches"]),
        "mount_plan": [],
    }
sys.stdout.write(json.dumps(out))
""",
        )
        openshell_script = _write_mock_cli_driver(
            tmp_path / "mock-openshell-dump",
            """\
import json, sys
from sandbox_verify.extractors.openshell import (
    OpenShellPolicyConfig, extract_openshell_landlock,
)
req = json.loads(sys.stdin.read())
fs_pol = req.get("filesystem_policy") or {}
cfg = OpenShellPolicyConfig(
    read_only=list(fs_pol.get("read_only", [])),
    read_write=list(fs_pol.get("read_write", [])),
    include_workdir=bool(fs_pol.get("include_workdir", False)),
    workdir=req.get("workdir"),
    compatibility=str(req.get("compatibility", "best_effort")),
    path_open_mode="current_user" if req.get("path_open_mode") == "current_user" else "privileged",
    abi_version=int(req.get("abi_version", 3)),
)
m = extract_openshell_landlock(cfg, execution_mode="mirror")
ll = m.landlock
out = {
    "target": "openshell",
    "backend": "landlock",
    "abi_version": ll.abi_version,
    "compatibility": ll.compatibility,
    "path_open_mode": "current_user" if ll.path_open_mode == "current_user" else "root",
    "ruleset_applied": ll.enforced,
    "handled_access_fs": ll.handled_access_fs,
    "handled_access_flags": list(ll.handled_access_flags),
    "rules": [
        {
            "configured_path": r.configured_path,
            "resolved_path": r.resolved_path,
            "mode": r.mode,
            "target_kind": r.target_kind,
            "access_mask": r.access_mask,
            "access_flags": list(r.access_flags),
            "followed_symlinks": list(r.followed_symlinks),
            "order": r.order,
        }
        for r in ll.rules
    ],
    "skipped_paths": [
        {
            "configured_path": s.configured_path,
            "mode": s.mode,
            "reason": s.reason,
            "fatal": s.fatal,
            "detail": s.detail or "",
        }
        for s in ll.skipped_paths
    ],
    "outcome": str(m.metadata["outcome"]),
    "upstream_kernel_availability": "Available(V5)",
    "upstream_prepare_outcome": str(m.metadata["outcome"]),
}
sys.stdout.write(json.dumps(out))
""",
        )

        out_4of4 = tmp_path / "real-4-of-4.json"
        env = dict(os.environ)
        env["PYTHONPATH"] = str(REPO_ROOT / "src")
        env["SANDBOX_VERIFY_CODEX_DUMP_BIN"] = str(codex_script)
        env["SANDBOX_VERIFY_OPENSHELL_DUMP_BIN"] = str(openshell_script)

        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "sandbox_verify.extractors.real_upstream_check",
                "--require-all-real",
                "--out",
                str(out_4of4),
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"stderr={proc.stderr}\nstdout={proc.stdout}"
        raw_bytes = out_4of4.read_bytes()
        assert HygieneScanner().scan_file("real-4-of-4.json", raw_bytes) == []
        report = json.loads(raw_bytes.decode("utf-8"))
        assert report["summary"]["real_upstream_agents"] == 4
        assert report["summary"]["all_real_upstream"] is True
        assert report["summary"]["all_scenarios_passed"] is True
        assert report["hygiene_findings_count"] == 0
