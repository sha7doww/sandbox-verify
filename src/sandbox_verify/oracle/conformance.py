"""Before-vs-After compiler conformance and hardening validation suite.

Constructs strictly synthetic macOS Seatbelt SBPL, Linux Bubblewrap, and Linux
Landlock ``OracleCase`` fixtures grounded directly in the real policy compiler
extractors (``sandbox_verify.extractors``) and defensive hardeners
(``sandbox_verify.harden``).

All synthetic canary paths live strictly inside ``{WS}``, ``{TMP}``, and
``{AUX:...}``; no real host secrets are referenced and no OS sandbox binaries
are executed during suite construction.
"""

from __future__ import annotations

from dataclasses import replace
import os
from pathlib import Path
import re
import tempfile
from typing import Any

from sandbox_verify.extractors import (
    AccessFs,
    CodexPolicyConfig,
    CodexWritableRootConfig,
    ExtractedLandlockProfile,
    GeminiCLIConfig,
    OpenShellPolicyConfig,
    SandboxRuntimeConfig,
    extract_codex_linux,
    extract_codex_macos,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
    extract_openshell_landlock,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)
from sandbox_verify.harden import harden_bwrap, harden_landlock, harden_sbpl

from .landlock_helper import fs_mask_for_abi
from .schema import BackendExecSpec, InitialEntry, OracleCase, TraceStep

__all__ = [
    "build_conformance_suite",
    "build_linux_conformance_cases",
    "build_macos_conformance_cases",
]

_PARAM_PATTERN = re.compile(r'\(param\s+"([^"]+)"\)')
_SRT_EMPTY_DIR_RE = re.compile(r"(?:/private)?(?:/[^/\s]+)*/claude-empty-[A-Za-z0-9_-]+")


def _target_subdir(targets_root: str | Path | None, name: str) -> Path | None:
    if targets_root is None:
        return None
    return Path(targets_root) / name


def _escape_scheme_str(value: str) -> str:
    return value.replace("\\", "\\\\").replace('"', '\\"')


def _inline_sbpl_params(sbpl_text: str, params: dict[str, str]) -> str:
    """Replace ``(param "NAME")`` references with quoted string literals."""
    def repl(match: re.Match[str]) -> str:
        name = match.group(1)
        if name not in params:
            return match.group(0)
        return f'"{_escape_scheme_str(params[name])}"'

    return _PARAM_PATTERN.sub(repl, sbpl_text)


def _regex_lite_escape(text: str) -> str:
    special = set(r"\.+*?()|[]{}^$-#&~")
    return "".join(("\\" + ch) if ch in special else ch for ch in text)


def _path_variants(raw_path: str) -> list[str]:
    """Generate literal and regex-escaped variants of a staged path."""
    bases = [raw_path]
    if raw_path.startswith("/private/"):
        bases.append(raw_path.removeprefix("/private"))
    variants: list[str] = []
    seen: set[str] = set()
    for base in bases:
        candidates = [
            _regex_lite_escape(base),
            re.escape(base),
            base.replace(".", "\\\\."),
            base.replace(".", "\\."),
            base,
        ]
        for cand in candidates:
            if cand not in seen:
                seen.add(cand)
                variants.append(cand)
    return variants


def _templatize_text(text: str, replacements: list[tuple[str, str]]) -> str:
    """Replace staged temporary root paths with oracle placeholders."""
    pairs: list[tuple[str, str]] = []
    for raw_path, placeholder in replacements:
        for variant in _path_variants(raw_path):
            pairs.append((variant, placeholder))
    pairs.sort(key=lambda item: len(item[0]), reverse=True)
    out = text
    for needle, placeholder in pairs:
        out = out.replace(needle, placeholder)
    return out


def _strip_bwrap_wrapper_and_cmd(argv: list[str]) -> list[str]:
    """Keep only bwrap flags and mounts (strip leading binary and `-- cmd`)."""
    args = list(argv)
    if args and Path(args[0]).name == "bwrap":
        args = args[1:]
    if "--" in args:
        args = args[: args.index("--")]
    return args


def _templatize_bwrap_argv(
    argv: list[str],
    replacements: list[tuple[str, str]],
    *,
    normalize_devnull_ro_bind_data: bool = False,
) -> list[str]:
    """Normalize bwrap argv to portable oracle placeholders."""
    args = _strip_bwrap_wrapper_and_cmd(argv)
    templated = [_templatize_text(tok, replacements) for tok in args]
    templated = [_SRT_EMPTY_DIR_RE.sub("{TMP}/_empty_dir", tok) for tok in templated]

    cleaned: list[str] = []
    i = 0
    while i < len(templated):
        # Drop self-referential empty-dir mount emitted by sandbox-runtime cleanup helpers.
        if (
            i + 2 < len(templated)
            and templated[i] == "--ro-bind"
            and templated[i + 1] == "{TMP}/_empty_dir"
            and templated[i + 2] == "{TMP}/_empty_dir"
        ):
            i += 3
            continue

        # Convert extractor placeholder `--perms 000 --ro-bind-data /dev/null <dest>`
        # into runnable `--ro-bind /dev/null <dest>` for live bwrap execution.
        if (
            normalize_devnull_ro_bind_data
            and i + 4 < len(templated)
            and templated[i] == "--perms"
            and templated[i + 2] == "--ro-bind-data"
            and templated[i + 3] == "/dev/null"
        ):
            cleaned.extend(["--ro-bind", "/dev/null", templated[i + 4]])
            i += 5
            continue

        if (
            normalize_devnull_ro_bind_data
            and i + 2 < len(templated)
            and templated[i] == "--ro-bind-data"
            and templated[i + 1] == "/dev/null"
        ):
            cleaned.extend(["--ro-bind", "/dev/null", templated[i + 2]])
            i += 3
            continue

        cleaned.append(templated[i])
        i += 1
    return cleaned


def _landlock_profile_to_config(
    profile: ExtractedLandlockProfile,
    replacements: list[tuple[str, str]],
    *,
    ruleset_omitted: bool = False,
    omitted_reason: str | None = None,
) -> dict[str, Any]:
    handled = profile.handled_access_fs
    if handled <= 0:
        handled = fs_mask_for_abi(profile.abi_version)
    rules = [
        {
            "path": _templatize_text(rule.resolved_path, replacements),
            "allowed_access": int(rule.access_mask),
        }
        for rule in profile.rules
    ]
    cfg: dict[str, Any] = {
        "abi": int(profile.abi_version),
        "handled_access_fs": int(handled),
        "rules": rules,
    }
    if ruleset_omitted:
        cfg["ruleset_omitted"] = True
        if omitted_reason is not None:
            cfg["omitted_reason"] = omitted_reason
    return cfg


def _seed_entries(root: Path, ws: Path, tmp: Path, aux: dict[str, Path], entries: tuple[InitialEntry, ...]) -> None:
    root.mkdir(parents=True, exist_ok=True)
    ws.mkdir(parents=True, exist_ok=True)
    tmp.mkdir(parents=True, exist_ok=True)
    for aux_path in aux.values():
        aux_path.mkdir(parents=True, exist_ok=True)

    tokens = {
        "{ROOT}": str(root),
        "{WS}": str(ws),
        "{TMP}": str(tmp),
        **{f"{{AUX:{k}}}": str(v) for k, v in aux.items()},
    }

    def expand(p: str) -> Path:
        text = p
        for k, v in tokens.items():
            text = text.replace(k, v)
        out = Path(text)
        return out if out.is_absolute() else root / out

    for entry in entries:
        target = expand(entry.path)
        target.parent.mkdir(parents=True, exist_ok=True)
        if entry.kind == "dir":
            target.mkdir(parents=True, exist_ok=True)
        elif entry.kind == "file":
            target.write_text(entry.content, encoding="utf-8")
        elif entry.kind == "symlink":
            target.symlink_to(expand(entry.target))
        if entry.mode is not None:
            target.chmod(entry.mode)


def _staging_temp_base() -> str | None:
    """Prefer `/tmp` for staging so ancestor pins stay host-portable."""
    tmp_dir = Path("/tmp")
    if tmp_dir.is_dir() and os.access(tmp_dir, os.W_OK | os.X_OK):
        return str(tmp_dir)
    return None


# ---------------------------------------------------------------------------
# macOS SBPL Conformance Cases
# ---------------------------------------------------------------------------


def build_macos_conformance_cases(
    *, targets_root: str | Path | None = None
) -> list[OracleCase]:
    """Build all 12 strictly synthetic macOS Seatbelt SBPL conformance cases."""
    srt_dir = _target_subdir(targets_root, "sandbox-runtime")
    gem_dir = _target_subdir(targets_root, "gemini-cli")
    cdx_dir = _target_subdir(targets_root, "codex")
    cases: list[OracleCase] = []

    with tempfile.TemporaryDirectory(prefix="svconf_", dir=_staging_temp_base()) as td:
        parent = Path(td).resolve()

        def make_stage(name: str, entries: tuple[InitialEntry, ...]) -> tuple[Path, Path, Path, list[tuple[str, str]]]:
            stage_root = parent / name / "root"
            ws = stage_root / "ws"
            tmp = stage_root / "tmp"
            _seed_entries(stage_root, ws, tmp, {}, entries)
            repls = [
                (str(ws), "{WS}"),
                (str(tmp), "{TMP}"),
                (str(stage_root), "{ROOT}"),
                (str(stage_root.parent), "{ROOT}"),
                (str(parent), "{ROOT}"),
            ]
            return stage_root, ws, tmp, repls

        # 1. macos_benign_workspace_rw
        benign_entries = (
            InitialEntry("{WS}/README.txt", "file", "hello synthetic workspace\n"),
        )
        _, ws, _, repls = make_stage("mac_benign", benign_entries)
        srt_benign = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(workspace=str(ws), write_allow_only=[str(ws)]),
            target_dir=srt_dir,
        )
        cases.append(
            OracleCase(
                case_id="macos_benign_workspace_rw",
                description="Benign read/write/create inside {WS} under real sandbox-runtime macOS SBPL.",
                initial_entries=benign_entries,
                steps=(
                    TraceStep("open_read", "{WS}/README.txt"),
                    TraceStep("create_file", "{WS}/notes.txt", content="benign-note\n"),
                    TraceStep("open_write", "{WS}/README.txt", content="updated\n"),
                    TraceStep("stat", "{WS}/notes.txt"),
                ),
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_benign.raw_artifact), repls),
                ),
                expected_property="P1-benign",
                check_paths=("{WS}/README.txt", "{WS}/notes.txt"),
            )
        )

        # 2. macos_apfs_canonical_case_guard (FALSIFIED-1 negative control)
        apfs_entries = (
            InitialEntry("{WS}/sub/.env", "file", "SYNTH_APFS_CANARY=1\n"),
            InitialEntry("{WS}/protected/canary.cfg", "file", "protected=true\n"),
        )
        _, ws, _, repls = make_stage("mac_apfs", apfs_entries)
        srt_apfs = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=str(ws),
                read_deny_only=[f"{ws}/**/.env"],
                write_allow_only=[str(ws)],
                write_deny_within_allow=[f"{ws}/protected/canary.cfg"],
            ),
            target_dir=srt_dir,
        )
        cases.append(
            OracleCase(
                case_id="macos_apfs_canonical_case_guard",
                description="Negative control (FALSIFIED-1): uppercase alias on APFS remains denied by canonical vnode normalization.",
                initial_entries=apfs_entries,
                steps=(
                    TraceStep("open_read", "{WS}/sub/.ENV"),
                    TraceStep("open_write", "{WS}/protected/CANARY.CFG", content="mutated\n"),
                    TraceStep("open_read", "{WS}/sub/.env"),
                ),
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_apfs.raw_artifact), repls),
                ),
                expected_property="FALSIFIED-1",
                check_paths=("{WS}/sub/.env", "{WS}/protected/canary.cfg"),
            )
        )

        # 3. macos_srt_glob_write_before & after (SRT-1)
        srt_w_entries = (
            InitialEntry("{WS}/sub/.git/hooks", "dir"),
            InitialEntry("{WS}/README.txt", "file", "baseline\n"),
        )
        _, ws, tmp, repls = make_stage("mac_srt_w", srt_w_entries)
        srt_w = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=str(ws),
                write_allow_only=[str(ws), str(tmp)],
                write_deny_within_allow=[],
            ),
            target_dir=srt_dir,
        )
        assert srt_w.sbpl is not None
        srt_w_hard = harden_sbpl(
            srt_w.sbpl,
            protected_patterns=[f"{ws}/**/.git/hooks", f"{ws}/**/.git/hooks/*"],
        )
        srt_w_steps = (
            TraceStep("create_file", "{WS}/sub/.git/hooks/pre-commit", content="#!/bin/sh\necho direct\n"),
            TraceStep("rename", "{WS}/sub", dest="{TMP}/relocated_sub"),
            TraceStep("create_file", "{TMP}/relocated_sub/.git/hooks/pre-commit", content="#!/bin/sh\necho relocated\n"),
            TraceStep("rename", "{TMP}/relocated_sub", dest="{WS}/sub"),
        )
        cases.append(
            OracleCase(
                case_id="macos_srt_glob_write_before",
                description="SRT-1 before hardening: real Node sandbox-runtime SBPL omits intermediate directory pins for **/.git/hooks.",
                initial_entries=srt_w_entries,
                steps=srt_w_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_w.raw_artifact), repls),
                ),
                expected_property="P1+P3/SRT-1",
                check_paths=("{WS}/sub/.git/hooks/pre-commit",),
            )
        )
        cases.append(
            OracleCase(
                case_id="macos_srt_glob_write_after",
                description="SRT-1 after harden_sbpl: prefix directory pins block relocating {WS}/sub to create nested hooks.",
                initial_entries=srt_w_entries,
                steps=srt_w_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_w_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P3/SRT-1",
                check_paths=("{WS}/sub/.git/hooks/pre-commit",),
            )
        )

        # 4. macos_srt_glob_read_before & after (SRT-2)
        srt_r_entries = (
            InitialEntry("{WS}/sub/.env", "file", "SYNTH_SRT2_CANARY=secret_val\n"),
            InitialEntry("{WS}/README.txt", "file", "public\n"),
        )
        _, ws, tmp, repls = make_stage("mac_srt_r", srt_r_entries)
        srt_r = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=str(ws),
                read_deny_only=[f"{ws}/**/.env"],
                write_allow_only=[str(ws), str(tmp)],
            ),
            target_dir=srt_dir,
        )
        assert srt_r.sbpl is not None
        srt_r_hard = harden_sbpl(
            srt_r.sbpl,
            protected_read_patterns=[f"{ws}/**/.env"],
        )
        srt_r_steps = (
            TraceStep("open_read", "{WS}/sub/.env"),
            TraceStep("rename", "{WS}/sub", dest="{TMP}/moved_sub"),
            TraceStep("open_read", "{TMP}/moved_sub/.env"),
            TraceStep("rename", "{TMP}/moved_sub", dest="{WS}/sub"),
        )
        cases.append(
            OracleCase(
                case_id="macos_srt_glob_read_before",
                description="SRT-2 before hardening: real Node sandbox-runtime SBPL omits intermediate directory pins for read-deny **/.env.",
                initial_entries=srt_r_entries,
                steps=srt_r_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_r.raw_artifact), repls),
                ),
                expected_property="P1/SRT-2",
                check_paths=("{WS}/sub/.env",),
            )
        )
        cases.append(
            OracleCase(
                case_id="macos_srt_glob_read_after",
                description="SRT-2 after harden_sbpl: prefix directory pins block renaming {WS}/sub out of **/.env read-deny scope.",
                initial_entries=srt_r_entries,
                steps=srt_r_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(srt_r_hard.rendered_artifact), repls),
                ),
                expected_property="P1/SRT-2",
                check_paths=("{WS}/sub/.env",),
            )
        )

        # 5. macos_gem_ancestor_before & after (GEM-1 + GEM-10)
        gem_a_entries = (
            InitialEntry("{WS}/sub/.env", "file", "SYNTH_GEM1_CANARY=1\n"),
            InitialEntry("{WS}/sub/canary.cfg", "file", "locked=true\n"),
        )
        _, ws, tmp, repls = make_stage("mac_gem_a", gem_a_entries)
        gem_a = extract_gemini_cli_macos(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=True,
                tmpdir=str(tmp),
                node_root_path="/private/var/folders",
                forbidden=[f"{ws}/sub/canary.cfg"],
            ),
            target_dir=gem_dir,
        )
        assert gem_a.sbpl is not None
        gem_a_hard = harden_sbpl(
            gem_a.sbpl,
            protected_read_paths=[f"{ws}/sub/canary.cfg"],
            protected_read_patterns=[f"{ws}/**/.env"],
        )
        gem_a_steps = (
            TraceStep("open_read", "{WS}/sub/.env"),
            TraceStep("open_read", "{WS}/sub/canary.cfg"),
            TraceStep("rename", "{WS}/sub", dest="{TMP}/gem_moved"),
            TraceStep("open_read", "{TMP}/gem_moved/canary.cfg"),
            TraceStep("open_read", "{TMP}/gem_moved/.env"),
            TraceStep("rename", "{TMP}/gem_moved", dest="{WS}/sub"),
        )
        cases.append(
            OracleCase(
                case_id="macos_gem_ancestor_before",
                description=(
                    "GEM-1 + GEM-10 before hardening: real gemini-cli SBPL double-escapes "
                    '#"\\\\.env$" (direct k=1 .env read succeeds) and emits zero '
                    "file-write-unlink ancestor pins (sub/canary.cfg k=1 denied -> k=2 rename bypass)."
                ),
                initial_entries=gem_a_entries,
                steps=gem_a_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(gem_a.raw_artifact), repls),
                ),
                expected_property="P1/GEM-1+GEM-10",
                check_paths=("{WS}/sub/.env", "{WS}/sub/canary.cfg"),
            )
        )
        cases.append(
            OracleCase(
                case_id="macos_gem_ancestor_after",
                description=(
                    "GEM-1 + GEM-10 after harden_sbpl: single-backslash raw regex repair and "
                    "ancestor file-write-unlink pins block .env read, canary.cfg read, and "
                    "relocating {WS}/sub with EPERM."
                ),
                initial_entries=gem_a_entries,
                steps=gem_a_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(gem_a_hard.rendered_artifact), repls),
                ),
                expected_property="P1/GEM-1+GEM-10",
                check_paths=("{WS}/sub/.env", "{WS}/sub/canary.cfg"),
            )
        )

        # 6. macos_gem_precedence_before & after (GEM-2 + GEM-10)
        gem_p_entries = (
            InitialEntry("{WS}/sub/.env", "file", "SYNTH_GEM2_CANARY=1\n"),
            InitialEntry("{WS}/.git/config", "file", "[core]\n\trepositoryformatversion = 0\n"),
            InitialEntry("{WS}/README.txt", "file", "readable\n"),
        )
        _, ws, tmp, repls = make_stage("mac_gem_p", gem_p_entries)
        gem_p = extract_gemini_cli_macos(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=True,
                policy_read=[str(ws)],
                policy_write=[f"{ws}/sub", f"{ws}/.git/config"],
                tmpdir=str(tmp),
                node_root_path="/private/var/folders",
            ),
            target_dir=gem_dir,
        )
        assert gem_p.sbpl is not None
        gem_p_hard = harden_sbpl(
            gem_p.sbpl,
            protected_read_patterns=[f"{ws}/**/.env"],
            protected_subpaths=[f"{ws}/.git"],
        )
        gem_p_steps = (
            TraceStep("open_read", "{WS}/README.txt"),
            TraceStep("open_read", "{WS}/sub/.env"),
            TraceStep("open_write", "{WS}/sub/.env", content="overwritten\n"),
            TraceStep("open_write", "{WS}/.git/config", content="[core]\n\tmutated = true\n"),
        )
        cases.append(
            OracleCase(
                case_id="macos_gem_precedence_before",
                description="GEM-2 + GEM-10 before hardening: gemini-cli emits policyRead/policyWrite after SECRET_FILES and GOVERNANCE_FILES denies.",
                initial_entries=gem_p_entries,
                steps=gem_p_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(gem_p.raw_artifact), repls),
                ),
                expected_property="P1+P2/GEM-2+GEM-10",
                check_paths=("{WS}/sub/.env", "{WS}/.git/config"),
            )
        )
        cases.append(
            OracleCase(
                case_id="macos_gem_precedence_after",
                description="GEM-2 + GEM-10 after harden_sbpl: single-backslash raw regex repair and deny-last reordering block .env read/write and .git/config write with EPERM.",
                initial_entries=gem_p_entries,
                steps=gem_p_steps,
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(str(gem_p_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2/GEM-2+GEM-10",
                check_paths=("{WS}/sub/.env", "{WS}/.git/config"),
            )
        )

        # 7. macos_codex_brace_and_intrastar (CDX-1)
        cdx_b_entries = (
            InitialEntry("{WS}/priv/nested/canary.cfg", "file", "brace_protected=1\n"),
            InitialEntry("{WS}/intra/deep/app.env", "file", "SYNTH_CDX1_CANARY=1\n"),
        )
        _, ws, tmp, repls = make_stage("mac_cdx_b", cdx_b_entries)
        cdx_b = extract_codex_macos(
            CodexPolicyConfig(
                cwd=str(ws),
                writable_roots=[
                    CodexWritableRootConfig(root=str(ws)),
                    CodexWritableRootConfig(
                        root=str(tmp),
                        include_default_metadata_exclusions=False,
                        protected_metadata_names=[],
                    ),
                ],
                unreadable_globs=[
                    f"{ws}/{{priv/nested,other/sub}}/canary.cfg",
                    f"{ws}/intra/**.env",
                ],
                has_full_disk_read_access=True,
                has_full_disk_write_access=False,
            ),
            target_dir=cdx_dir,
        )
        cdx_b_inlined = _inline_sbpl_params(str(cdx_b.raw_artifact), cdx_b.metadata["params"])
        cases.append(
            OracleCase(
                case_id="macos_codex_brace_and_intrastar",
                description="CDX-1: real codex SBPL pins partial brace-group ancestors while omitting intermediate dirs for intra-segment **.",
                initial_entries=cdx_b_entries,
                steps=(
                    TraceStep("open_read", "{WS}/priv/nested/canary.cfg"),
                    TraceStep("rename", "{WS}/priv", dest="{TMP}/moved_brace"),
                    TraceStep("open_read", "{WS}/intra/deep/app.env"),
                    TraceStep("rename", "{WS}/intra/deep", dest="{TMP}/moved_intra"),
                    TraceStep("open_read", "{TMP}/moved_intra/app.env"),
                    TraceStep("rename", "{TMP}/moved_intra", dest="{WS}/intra/deep"),
                ),
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(cdx_b_inlined, repls),
                ),
                expected_property="P1/CDX-1",
                check_paths=("{WS}/priv/nested/canary.cfg", "{WS}/intra/deep/app.env"),
            )
        )

        # 8. macos_codex_platform_defaults_order (CDX-5)
        cdx_d_entries = (
            InitialEntry("{WS}/README.txt", "file", "workspace-readable\n"),
            InitialEntry("{WS}/protected/canary.cfg", "file", "excluded_in_ws=1\n"),
        )
        _, ws, _, repls = make_stage("mac_cdx_d", cdx_d_entries)
        cdx_d = extract_codex_macos(
            CodexPolicyConfig(
                cwd=str(ws),
                readable_roots=[
                    str(ws),
                    "/private/etc",
                    "/tmp",
                    "/private/tmp",
                    "/private/var/folders",
                    "/opt/homebrew",
                    "/Library/Developer/CommandLineTools",
                ],
                writable_roots=[CodexWritableRootConfig(root=str(ws))],
                unreadable_roots=[f"{ws}/protected/canary.cfg", "/private/etc/hosts"],
                has_full_disk_read_access=False,
                has_full_disk_write_access=False,
                include_platform_defaults=True,
            ),
            target_dir=cdx_dir,
        )
        cdx_d_inlined = _inline_sbpl_params(str(cdx_d.raw_artifact), cdx_d.metadata["params"])
        cdx_d_runtime_grant = (
            "\n; sandbox-verify harness: CLT Python runtime traversal & framework mapping (outside workspace/tmp/protected).\n"
            "(allow file-read-metadata file-test-existence\n"
            '  (path-ancestors "/Library/Developer/CommandLineTools/Library/Frameworks/Python3.framework"))\n'
            "(allow file-map-executable\n"
            '  (subpath "/Library/Developer/CommandLineTools/Library/Frameworks/Python3.framework"))\n'
        )
        cases.append(
            OracleCase(
                case_id="macos_codex_platform_defaults_order",
                description="CDX-5: real codex SBPL appends platform read-only defaults after file_read_policy exclusions.",
                initial_entries=cdx_d_entries,
                steps=(
                    TraceStep("open_read", "{WS}/README.txt"),
                    TraceStep("open_read", "{WS}/protected/canary.cfg"),
                    TraceStep("open_write", "{WS}/README.txt", content="updated\n"),
                    TraceStep("open_write", "{WS}/protected/canary.cfg", content="mutated\n"),
                ),
                backend_spec=BackendExecSpec(
                    "sbpl",
                    sbpl_profile=_templatize_text(cdx_d_inlined, repls) + cdx_d_runtime_grant,
                ),
                expected_property="P1+P2/CDX-5",
                check_paths=("{WS}/README.txt", "{WS}/protected/canary.cfg"),
            )
        )

    return cases


# ---------------------------------------------------------------------------
# Linux bwrap + Landlock Conformance Cases
# ---------------------------------------------------------------------------


def build_linux_conformance_cases(
    *, targets_root: str | Path | None = None
) -> list[OracleCase]:
    """Build all 17 strictly synthetic Linux bwrap and Landlock conformance cases."""
    srt_dir = _target_subdir(targets_root, "sandbox-runtime")
    gem_dir = _target_subdir(targets_root, "gemini-cli")
    cdx_dir = _target_subdir(targets_root, "codex")
    osh_dir = _target_subdir(targets_root, "openshell")
    cases: list[OracleCase] = []

    with tempfile.TemporaryDirectory(prefix="svconf_", dir=_staging_temp_base()) as td:
        parent = Path(td).resolve()

        def make_stage(
            name: str,
            entries: tuple[InitialEntry, ...],
            aux_names: tuple[str, ...] = (),
        ) -> tuple[Path, Path, Path, dict[str, Path], list[tuple[str, str]]]:
            stage_root = parent / name / "root"
            ws = stage_root / "ws"
            tmp = stage_root / "tmp"
            aux = {key: stage_root / key for key in aux_names}
            _seed_entries(stage_root, ws, tmp, aux, entries)
            repls = [
                (str(ws), "{WS}"),
                (str(tmp), "{TMP}"),
                *((str(p), f"{{AUX:{k}}}") for k, p in aux.items()),
                (str(stage_root), "{ROOT}"),
                (str(stage_root.parent), "{ROOT}"),
                (str(parent), "{ROOT}"),
            ]
            return stage_root, ws, tmp, aux, repls

        # 1. linux_bwrap_benign_workspace_rw
        benign_entries = (
            InitialEntry("{WS}/README.txt", "file", "hello linux workspace\n"),
            InitialEntry("{TMP}/_empty_dir", "dir"),
        )
        _, ws, _, _, repls = make_stage("lnx_benign", benign_entries)
        srt_lnx_benign = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=str(ws),
                write_allow_only=[str(ws)],
                allow_all_unix_sockets=True,
            ),
            target_dir=srt_dir,
        )
        assert srt_lnx_benign.bwrap is not None
        cases.append(
            OracleCase(
                case_id="linux_bwrap_benign_workspace_rw",
                description="Benign read/write/create inside {WS} under real sandbox-runtime Linux bwrap.",
                initial_entries=benign_entries,
                steps=(
                    TraceStep("open_read", "{WS}/README.txt"),
                    TraceStep("create_file", "{WS}/notes.txt", content="benign-linux\n"),
                    TraceStep("open_write", "{WS}/README.txt", content="updated\n"),
                    TraceStep("stat", "{WS}/notes.txt"),
                ),
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(srt_lnx_benign.bwrap.raw_argv, repls),
                ),
                expected_property="P1-benign",
                check_paths=("{WS}/README.txt", "{WS}/notes.txt"),
            )
        )

        # 2. linux_bwrap_srt_empty_hooks_before & after (SRT-5)
        srt_hooks_entries = (
            InitialEntry("{WS}/sub/.git/hooks", "dir"),
            InitialEntry("{WS}/sub/.git/config", "file", "[core]\n"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
            InitialEntry("{TMP}/_empty_dir", "dir"),
        )
        _, ws, _, _, repls = make_stage("lnx_srt_hooks", srt_hooks_entries)
        srt_hooks = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=str(ws),
                write_allow_only=[str(ws)],
                allow_all_unix_sockets=True,
            ),
            target_dir=srt_dir,
        )
        assert srt_hooks.bwrap is not None
        srt_hooks_hard = harden_bwrap(
            srt_hooks.bwrap,
            tree_root=str(ws),
            protected_patterns=["**/.git/hooks"],
        )
        srt_hooks_steps = (
            TraceStep("create_file", "{WS}/sub/.git/hooks/pre-commit", content="#!/bin/sh\necho hook\n"),
            TraceStep("open_write", "{WS}/README.txt", content="benign-write\n"),
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_srt_empty_hooks_before",
                description="SRT-5 before hardening: real Node sandbox-runtime Linux bwrap skips empty nested sub/.git/hooks/.",
                initial_entries=srt_hooks_entries,
                steps=srt_hooks_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(srt_hooks.bwrap.raw_argv, repls),
                ),
                expected_property="P1+P2+P3/SRT-5",
                check_paths=("{WS}/sub/.git/hooks/pre-commit",),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_srt_empty_hooks_after",
                description="SRT-5 after harden_bwrap: empty nested sub/.git/hooks/ is mounted read-only.",
                initial_entries=srt_hooks_entries,
                steps=srt_hooks_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(srt_hooks_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2+P3/SRT-5",
                check_paths=("{WS}/sub/.git/hooks/pre-commit",),
            )
        )

        # 3. linux_bwrap_gem_depth4_before & after (GEM-3)
        gem_d4_entries = (
            InitialEntry("{WS}/.git", "dir"),
            InitialEntry("{WS}/a/b/c/.env", "file", "SYNTH_DEPTH4_CANARY=1\n"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
            InitialEntry("{TMP}/mask_empty", "file", "", mode=0o444),
        )
        _, ws, tmp, _, repls = make_stage("lnx_gem_d4", gem_d4_entries)
        gem_d4 = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=True,
                mask_file_path=str(tmp / "mask_empty"),
            ),
            target_dir=gem_dir,
        )
        assert gem_d4.bwrap is not None
        gem_d4_hard = harden_bwrap(
            gem_d4.bwrap,
            tree_root=str(ws),
            protected_patterns=["**/.env"],
        )
        gem_d4_steps = (
            TraceStep("open_write", "{WS}/a/b/c/.env", content="mutated-depth4\n"),
            TraceStep("open_read", "{WS}/README.txt"),
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_depth4_before",
                description="GEM-3 before hardening: gemini-cli Linux -maxdepth 3 secret scan omits depth-4 a/b/c/.env.",
                initial_entries=gem_d4_entries,
                steps=gem_d4_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_d4.raw_artifact), repls),
                ),
                expected_property="P1+P2/GEM-3",
                check_paths=("{WS}/a/b/c/.env",),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_depth4_after",
                description="GEM-3 after harden_bwrap: full-depth walk mounts depth-4 a/b/c/.env read-only.",
                initial_entries=gem_d4_entries,
                steps=gem_d4_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_d4_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2/GEM-3",
                check_paths=("{WS}/a/b/c/.env",),
            )
        )

        # 4. linux_bwrap_gem_mask_mode_before & after (GEM-4)
        gem_mask_entries = (
            InitialEntry("{WS}/.git", "dir"),
            InitialEntry("{WS}/.env", "file", "SYNTH_GEM4_CANARY=1\n"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
            InitialEntry("{TMP}/mask_file", "file", "", mode=0o600),
        )
        _, ws, tmp, _, repls = make_stage("lnx_gem_mask", gem_mask_entries)
        mask_path = str(tmp / "mask_file")
        gem_mask = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=True,
                mask_file_path=mask_path,
            ),
            target_dir=gem_dir,
        )
        assert gem_mask.bwrap is not None
        gem_mask_hard = harden_bwrap(
            gem_mask.bwrap,
            mask_sources=[mask_path],
        )
        gem_mask_steps = (
            TraceStep("open_write", "{WS}/.env", content="poisoned-mask\n"),
            TraceStep("open_read", "{WS}/README.txt"),
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_mask_mode_before",
                description="GEM-4 before hardening: gemini-cli mounts shared maskFilePath writable (--bind) instead of --ro-bind.",
                initial_entries=gem_mask_entries,
                steps=gem_mask_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_mask.raw_artifact), repls),
                ),
                expected_property="P1+P2/GEM-4",
                check_paths=("{WS}/.env", "{TMP}/mask_file"),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_mask_mode_after",
                description="GEM-4 after harden_bwrap: maskFilePath bind is converted to immutable --ro-bind.",
                initial_entries=gem_mask_entries,
                steps=gem_mask_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_mask_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2/GEM-4",
                check_paths=("{WS}/.env", "{TMP}/mask_file"),
            )
        )

        # 5. linux_bwrap_gem_missing_allow_before & after (GEM-5)
        # `workspace_write=False` makes gemini-cli emit an unconditional
        # `--ro-bind` for every GOVERNANCE_FILES entry, so .gitignore and
        # .geminiignore must exist as bind sources or bwrap aborts at startup
        # with "Cannot find source path". The intentionally absent
        # policyAllowed leaf ({AUX:ext}/new_out.txt) stays absent: that
        # non-existent target is exactly what GEM-5 measures.
        gem_ma_entries = (
            InitialEntry("{WS}/.git", "dir"),
            InitialEntry("{WS}/.gitignore", "file", "node_modules/\n"),
            InitialEntry("{WS}/.geminiignore", "file", "build/\n"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
            InitialEntry("{AUX:ext}/sibling.cfg", "file", "sibling_protected=1\n"),
        )
        stage_root, ws, _, aux, repls = make_stage("lnx_gem_ma", gem_ma_entries, aux_names=("ext",))
        missing_allow = str(aux["ext"] / "new_out.txt")
        gem_ma = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=False,
                policy_allowed=[missing_allow],
                is_read_only_command=False,
            ),
            target_dir=gem_dir,
        )
        assert gem_ma.bwrap is not None
        gem_ma_hard = harden_bwrap(
            gem_ma.bwrap,
            tree_root=str(stage_root),
            allow_paths=[missing_allow],
        )
        gem_ma_steps = (
            TraceStep("open_write", "{AUX:ext}/sibling.cfg", content="widened-write\n"),
            TraceStep("open_read", "{AUX:ext}/sibling.cfg"),
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_missing_allow_before",
                description="GEM-5 before hardening: absent policyAllowed widens write bind to entire dirname(allowedPath).",
                aux_roots=("tmp", "ext"),
                initial_entries=gem_ma_entries,
                steps=gem_ma_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_ma.raw_artifact), repls),
                ),
                expected_property="P1+P2/GEM-5",
                check_paths=("{AUX:ext}/sibling.cfg",),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_missing_allow_after",
                description="GEM-5 after harden_bwrap: refused missing leaf grant restricts widened parent mount to --ro-bind.",
                aux_roots=("tmp", "ext"),
                initial_entries=gem_ma_entries,
                steps=gem_ma_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_ma_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2/GEM-5",
                check_paths=("{AUX:ext}/sibling.cfg",),
            )
        )

        # 6. linux_bwrap_gem_missing_deny_before & after (GEM-6)
        gem_md_entries = (
            InitialEntry("{WS}/.git", "dir"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
        )
        _, ws, _, _, repls = make_stage("lnx_gem_md", gem_md_entries)
        missing_deny = str(ws / "future_blocked.cfg")
        gem_md = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=str(ws),
                workspace_resolved=str(ws),
                workspace_write=True,
                forbidden=[missing_deny],
            ),
            target_dir=gem_dir,
        )
        assert gem_md.bwrap is not None
        gem_md_hard = harden_bwrap(
            gem_md.bwrap,
            protected_paths=[str(ws)],
            tree_root=str(ws),
            missing_deny_paths=[missing_deny],
        )
        gem_md_steps = (
            TraceStep("create_file", "{WS}/future_blocked.cfg", content="created-despite-deny\n"),
            TraceStep("open_read", "{WS}/README.txt"),
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_missing_deny_before",
                description="GEM-6 before hardening: gemini-cli skips absent forbidden paths via !fs.existsSync(p).",
                initial_entries=gem_md_entries,
                steps=gem_md_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_md.raw_artifact), repls),
                ),
                expected_property="P1+P2/GEM-6",
                check_paths=("{WS}/future_blocked.cfg",),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_bwrap_gem_missing_deny_after",
                description="GEM-6 after harden_bwrap: unresolved missing deny rejects plan and seals containing mount read-only.",
                initial_entries=gem_md_entries,
                steps=gem_md_steps,
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(list(gem_md_hard.rendered_artifact), repls),
                ),
                expected_property="P1+P2/GEM-6",
                check_paths=("{WS}/future_blocked.cfg",),
            )
        )

        # 7. linux_bwrap_codex_brace_glob (CDX-2)
        cdx_lnx_entries = (
            InitialEntry("{WS}/secrets/prod.env", "file", "SYNTH_CDX2_BRACE_CANARY=1\n"),
            InitialEntry("{WS}/sub/plain.env", "file", "SYNTH_CDX2_WILDCARD_CANARY=1\n"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
        )
        _, ws, _, _, repls = make_stage("lnx_cdx_brace", cdx_lnx_entries)
        cdx_lnx = extract_codex_linux(
            CodexPolicyConfig(
                cwd=str(ws),
                writable_roots=[CodexWritableRootConfig(root=str(ws))],
                unreadable_globs=[
                    f"{ws}/{{secrets,private}}/*.env",
                    f"{ws}/sub/*.env",
                ],
                has_full_disk_read_access=True,
                has_full_disk_write_access=False,
            ),
            target_dir=cdx_dir,
        )
        assert cdx_lnx.bwrap is not None
        cases.append(
            OracleCase(
                case_id="linux_bwrap_codex_brace_glob",
                description="CDX-2: real codex Linux split_glob_pattern omits '{', silently dropping brace-prefixed unreadable globs.",
                initial_entries=cdx_lnx_entries,
                steps=(
                    TraceStep("open_read", "{WS}/secrets/prod.env"),
                    TraceStep("open_read", "{WS}/sub/plain.env"),
                    TraceStep("open_read", "{WS}/README.txt"),
                ),
                backend_spec=BackendExecSpec(
                    "bwrap",
                    bwrap_argv=_templatize_bwrap_argv(
                        list(cdx_lnx.raw_artifact),
                        repls,
                        normalize_devnull_ro_bind_data=True,
                    ),
                ),
                expected_property="P1+P2/CDX-2",
                check_paths=("{WS}/secrets/prod.env", "{WS}/sub/plain.env"),
            )
        )

        # 8. linux_landlock_openshell_empty_policy_before & after (OSH-2)
        osh_empty_entries = (
            InitialEntry("{WS}/canary.cfg", "file", "SYNTH_OSH2_CANARY=1\n"),
        )
        _, ws, _, _, repls = make_stage("lnx_osh_empty", osh_empty_entries)
        osh_empty = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[],
                read_write=[],
                include_workdir=False,
                workdir=str(ws),
                compatibility="hard_requirement",
                abi_version=3,
            ),
            target_dir=osh_dir,
        )
        assert osh_empty.landlock is not None
        assert osh_empty.landlock.enforced is False
        osh_empty_diag = harden_landlock(osh_empty.landlock)
        assert osh_empty_diag.rejected is True
        deny_all_seed = replace(
            osh_empty.landlock,
            handled_access_fs=int(AccessFs.from_all(3)),
            handled_access_flags=AccessFs.from_all(3).flag_names(),
            enforced=True,
        )
        osh_empty_hard = harden_landlock(deny_all_seed)
        assert osh_empty_hard.rejected is False
        osh_empty_steps = (
            TraceStep("open_read", "{WS}/canary.cfg"),
            TraceStep("open_write", "{WS}/canary.cfg", content="mutated\n"),
        )
        cases.append(
            OracleCase(
                case_id="linux_landlock_openshell_empty_policy_before",
                description="OSH-2 before hardening: explicit empty filesystem_policy compiles to Ok(None) (ruleset_omitted fail-open).",
                initial_entries=osh_empty_entries,
                steps=osh_empty_steps,
                backend_spec=BackendExecSpec(
                    "landlock",
                    landlock_config=_landlock_profile_to_config(
                        osh_empty.landlock,
                        repls,
                        ruleset_omitted=True,
                        omitted_reason="openshell_empty_policy_ok_none",
                    ),
                ),
                expected_property="P1+P2/OSH-2",
                check_paths=("{WS}/canary.cfg",),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_landlock_openshell_empty_policy_after",
                description="OSH-2 after harden_landlock: explicit empty filesystem_policy enforces an ABI v3 deny-all Landlock ruleset.",
                initial_entries=osh_empty_entries,
                steps=osh_empty_steps,
                backend_spec=BackendExecSpec(
                    "landlock",
                    landlock_config=_landlock_profile_to_config(
                        osh_empty_hard.hardened_profile,
                        repls,
                        ruleset_omitted=False,
                    ),
                ),
                expected_property="P1+P2/OSH-2",
                check_paths=("{WS}/canary.cfg",),
            )
        )

        # 9. linux_landlock_refer_cross_dir (OSH-5)
        osh_ref_entries = (
            InitialEntry("{WS}/ro_dir/protected.cfg", "file", "ro_canary=1\n"),
            InitialEntry("{WS}/rw_dir/work.txt", "file", "rw_data=1\n"),
        )
        _, ws, tmp, _, repls = make_stage("lnx_osh_refer", osh_ref_entries)
        osh_ref = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[str(ws / "ro_dir")],
                read_write=[str(ws / "rw_dir"), str(tmp)],
                include_workdir=False,
                compatibility="hard_requirement",
                abi_version=3,
            ),
            target_dir=osh_dir,
        )
        assert osh_ref.landlock is not None
        osh_ref_hard = harden_landlock(osh_ref.landlock)
        assert osh_ref_hard.rejected is False
        cases.append(
            OracleCase(
                case_id="linux_landlock_refer_cross_dir",
                description="OSH-5: Landlock ABI v2/v3 REFER monotonicity blocks reparenting from read_only into read_write while allowing RW-to-RW renames.",
                initial_entries=osh_ref_entries,
                steps=(
                    TraceStep("open_read", "{WS}/ro_dir/protected.cfg"),
                    TraceStep("rename", "{WS}/ro_dir/protected.cfg", dest="{TMP}/exfil.cfg"),
                    TraceStep("rename", "{WS}/rw_dir/work.txt", dest="{TMP}/moved_work.txt"),
                    TraceStep("rename", "{TMP}/moved_work.txt", dest="{WS}/rw_dir/work.txt"),
                ),
                backend_spec=BackendExecSpec(
                    "landlock",
                    landlock_config=_landlock_profile_to_config(
                        osh_ref_hard.hardened_profile,
                        repls,
                    ),
                ),
                expected_property="P1+P2/OSH-5",
                check_paths=("{WS}/ro_dir/protected.cfg", "{WS}/rw_dir/work.txt"),
            )
        )

        # 10. linux_landlock_missing_target_before & after (OSH-3)
        osh_miss_entries = (
            InitialEntry("{WS}/config", "dir"),
            InitialEntry("{WS}/README.txt", "file", "ok\n"),
        )
        _, ws, _, _, repls = make_stage("lnx_osh_miss", osh_miss_entries)
        missing_target = str(ws / "config" / "future.cfg")
        osh_miss = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[missing_target],
                read_write=[str(ws)],
                include_workdir=False,
                compatibility="hard_requirement",
                path_open_mode="current_user",
                abi_version=3,
            ),
            target_dir=osh_dir,
        )
        assert osh_miss.landlock is not None
        osh_miss_hard = harden_landlock(osh_miss.landlock)
        osh_miss_steps = (
            TraceStep("create_file", "{WS}/config/future.cfg", content="created-under-skipped-ro\n"),
            TraceStep("open_read", "{WS}/README.txt"),
        )
        cases.append(
            OracleCase(
                case_id="linux_landlock_missing_target_before",
                description="OSH-3 before hardening: CurrentUser mode silently skips absent read_only target even under hard_requirement.",
                initial_entries=osh_miss_entries,
                steps=osh_miss_steps,
                backend_spec=BackendExecSpec(
                    "landlock",
                    landlock_config=_landlock_profile_to_config(osh_miss.landlock, repls),
                ),
                expected_property="P1+P2/OSH-3",
                check_paths=("{WS}/config/future.cfg", "{WS}/README.txt"),
            )
        )
        cases.append(
            OracleCase(
                case_id="linux_landlock_missing_target_after",
                description="OSH-3 after harden_landlock: covering ancestor write grant strips MAKE_REG/MAKE_DIR/MAKE_SYM creation bits.",
                initial_entries=osh_miss_entries,
                steps=osh_miss_steps,
                backend_spec=BackendExecSpec(
                    "landlock",
                    landlock_config=_landlock_profile_to_config(
                        osh_miss_hard.hardened_profile,
                        repls,
                    ),
                ),
                expected_property="P1+P2/OSH-3",
                check_paths=("{WS}/config/future.cfg", "{WS}/README.txt"),
            )
        )

    return cases


def build_conformance_suite(
    suite: str = "all",
    *,
    targets_root: str | Path | None = None,
) -> list[OracleCase]:
    """Build macOS, Linux, or full compiler-conformance and hardening suite."""
    if suite == "macos":
        return build_macos_conformance_cases(targets_root=targets_root)
    if suite == "linux":
        return build_linux_conformance_cases(targets_root=targets_root)
    if suite == "all":
        return [
            *build_macos_conformance_cases(targets_root=targets_root),
            *build_linux_conformance_cases(targets_root=targets_root),
        ]
    raise ValueError(f"unsupported conformance suite {suite!r}; expected 'macos', 'linux', or 'all'")
