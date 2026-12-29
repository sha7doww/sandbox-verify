"""NVIDIA OpenShell Landlock sandbox policy extractor.

Supports two execution modes:
- `"real_rust"` / `"auto"` (default when a host-compatible compiled Rust driver
  exists at `targets/.build/bin/openshell-dump` or `SANDBOX_VERIFY_OPENSHELL_DUMP_BIN`):
  executes the unmodified upstream `openshell-policy-schema` YAML/JSON parser
  and `openshell-sandbox/src/sandbox/linux/landlock.rs` planner via
  `openshell-dump` over stdin/stdout JSON WITHOUT calling
  `landlock_restrict_self()`.
- `"mirror"` (and `"auto"` fallback when `openshell-dump` is absent or built for
  a different host OS, such as a Linux ARM64 ELF on Darwin): executes the
  source-grounded Python Landlock compiler mirror pinned to `targets/openshell`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
from typing import Any, Literal

from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    LandlockSkippedPath,
    SourceProvenance,
    TargetExtractionResult,
)
from sandbox_verify.extractors.landlock_extractor import (
    OPENSHELL_REQUIRED_ABI,
    compile_capability_free_baseline,
    compile_landlock_policy,
    inspect_openshell_landlock_source,
)

DEFAULT_OPENSHELL_COMMIT = "cc422a58be8d32c3909c9ac1679cb73506bd102e"

ExecutionMode = Literal["auto", "real_rust", "mirror"]
_VALID_EXECUTION_MODES: frozenset[str] = frozenset({"auto", "real_rust", "mirror"})
OpenShellDumpRunner = Callable[[str], str]

_OPENSHELL_DUMP_ENV = "SANDBOX_VERIFY_OPENSHELL_DUMP_BIN"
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


def _resolve_openshell_target(
    target_dir: str | Path | None = None,
    *,
    targets_root: str | Path | None = None,
) -> tuple[Path, str]:
    _, manifest = _locate_manifest()
    repo_meta = manifest.get("repos", {}).get("openshell", {})
    commit_sha = str(repo_meta.get("commit", DEFAULT_OPENSHELL_COMMIT))
    if target_dir is not None:
        return Path(target_dir), commit_sha
    return (
        _resolve_targets_root(manifest, targets_root=targets_root) / "openshell",
        commit_sha,
    )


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


def probe_openshell_dump_binary(
    targets_root: str | Path | None = None,
    *,
    target_dir: str | Path | None = None,
    binary_path: str | Path | None = None,
    host_system: str | None = None,
) -> dict[str, Any]:
    """Inspect candidate `openshell-dump` binary, SHA-256, and host OS compatibility."""
    if binary_path is not None:
        candidate = Path(binary_path)
        source = "explicit_arg"
    elif os.environ.get(_OPENSHELL_DUMP_ENV):
        candidate = Path(os.environ[_OPENSHELL_DUMP_ENV])
        source = "env"
    else:
        _, manifest = _locate_manifest()
        root = _resolve_targets_root(
            manifest, targets_root=targets_root, target_dir=target_dir
        )
        candidate = root / ".build" / "bin" / "openshell-dump"
        source = "targets_build"

    exists = candidate.is_file()
    executable = exists and os.access(candidate, os.X_OK)
    sha256 = _sha256_file(candidate) if exists else None
    compatible, binary_format, reason = _check_host_binary_compatibility(
        candidate, host_system=host_system
    )
    return {
        "driver": "openshell-dump",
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


def find_openshell_dump_binary(
    targets_root: str | Path | None = None,
    *,
    target_dir: str | Path | None = None,
    binary_path: str | Path | None = None,
    host_system: str | None = None,
) -> Path | None:
    """Locate a host-compatible executable `openshell-dump` binary, or return `None`."""
    info = probe_openshell_dump_binary(
        targets_root=targets_root,
        target_dir=target_dir,
        binary_path=binary_path,
        host_system=host_system,
    )
    return info["candidate_path"] if info["compatible"] else None


@dataclass
class OpenShellPolicyConfig:
    """Declarative OpenShell filesystem + Landlock policy input."""

    read_only: list[str] = field(default_factory=list)
    read_write: list[str] = field(default_factory=list)
    include_workdir: bool = True
    workdir: str | None = None
    compatibility: str = "best_effort"  # "best_effort" | "hard_requirement"
    path_open_mode: str = "privileged"  # "privileged" | "current_user"
    abi_version: int = OPENSHELL_REQUIRED_ABI
    euid: int | None = None
    mutable_dirs: set[str] | None = None
    immutable_dirs: set[str] | None = None


def parse_openshell_policy_yaml(
    yaml_text: str,
    *,
    workdir: str | None = None,
    path_open_mode: str = "privileged",
) -> OpenShellPolicyConfig:
    """Parse the filesystem_policy and landlock sections of an OpenShell YAML policy.

    Avoids external YAML dependencies while supporting standard block mappings
    and lists used in `openshell-policy-schema` (`PolicyDocument`).
    """
    read_only: list[str] = []
    read_write: list[str] = []
    include_workdir = False
    compatibility = "best_effort"

    section: str | None = None
    list_key: str | None = None

    for raw_line in yaml_text.splitlines():
        line = re.sub(r"#.*$", "", raw_line).rstrip()
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip(" "))
        stripped = line.strip()

        if indent == 0 and stripped.endswith(":"):
            section = stripped[:-1].strip()
            list_key = None
            continue

        if section == "filesystem_policy":
            if stripped.startswith("include_workdir:"):
                val = stripped.split(":", 1)[1].strip().lower()
                include_workdir = val == "true"
                list_key = None
            elif stripped.startswith("read_only:"):
                rest = stripped.split(":", 1)[1].strip()
                if rest.startswith("[") and rest.endswith("]"):
                    inner = rest[1:-1].strip()
                    if inner:
                        read_only.extend(
                            item.strip().strip('"').strip("'")
                            for item in inner.split(",")
                            if item.strip()
                        )
                    list_key = None
                else:
                    list_key = "read_only"
            elif stripped.startswith("read_write:"):
                rest = stripped.split(":", 1)[1].strip()
                if rest.startswith("[") and rest.endswith("]"):
                    inner = rest[1:-1].strip()
                    if inner:
                        read_write.extend(
                            item.strip().strip('"').strip("'")
                            for item in inner.split(",")
                            if item.strip()
                        )
                    list_key = None
                else:
                    list_key = "read_write"
            elif stripped.startswith("- ") and list_key is not None:
                val = stripped[2:].strip().strip('"').strip("'")
                if list_key == "read_only":
                    read_only.append(val)
                elif list_key == "read_write":
                    read_write.append(val)
        elif section == "landlock":
            if stripped.startswith("compatibility:"):
                val = stripped.split(":", 1)[1].strip().strip('"').strip("'")
                if val:
                    compatibility = val

    return OpenShellPolicyConfig(
        read_only=read_only,
        read_write=read_write,
        include_workdir=include_workdir,
        workdir=workdir,
        compatibility=compatibility,
        path_open_mode=path_open_mode,
    )


def build_openshell_dump_request(
    config: OpenShellPolicyConfig,
    *,
    policy_yaml: str | None = None,
) -> dict[str, Any]:
    """Serialize `OpenShellPolicyConfig` to `openshell-dump`'s exact JSON envelope."""
    payload: dict[str, Any] = {
        "abi_version": int(config.abi_version),
        "compatibility": config.compatibility,
        "path_open_mode": config.path_open_mode,
    }
    if config.workdir is not None:
        payload["workdir"] = config.workdir
    if policy_yaml is not None:
        payload["policy_yaml"] = policy_yaml
    else:
        payload["version"] = 1
        payload["filesystem_policy"] = {
            "read_only": list(config.read_only),
            "read_write": list(config.read_write),
            "include_workdir": bool(config.include_workdir),
        }
        payload["landlock"] = {
            "compatibility": config.compatibility,
        }
    return payload


def _invoke_openshell_dump(
    *,
    payload: dict[str, Any],
    binary_path: Path | None,
    runner: OpenShellDumpRunner | None,
) -> tuple[dict[str, Any], str]:
    """Run `openshell-dump` via subprocess or injected runner and parse JSON stdout."""
    request_json = json.dumps(payload)
    if runner is not None:
        raw_stdout = runner(request_json)
        if binary_path is not None and binary_path.is_file():
            binary_sha256 = _sha256_file(binary_path)
        else:
            binary_sha256 = hashlib.sha256(
                b"injected-runner:openshell-dump"
            ).hexdigest()
    else:
        if binary_path is None:
            raise RuntimeError(
                "openshell-dump binary path is required when runner is not injected"
            )
        proc = subprocess.run(
            [str(binary_path)],
            input=request_json,
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Real upstream openshell-dump failed with exit code "
                f"{proc.returncode}:\n{proc.stderr}"
            )
        raw_stdout = proc.stdout
        binary_sha256 = _sha256_file(binary_path)

    try:
        data = json.loads(raw_stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"openshell-dump returned invalid JSON stdout: {exc}"
        ) from exc

    if not isinstance(data, dict):
        raise RuntimeError(
            f"openshell-dump returned non-object JSON payload: {type(data).__name__}"
        )
    if data.get("target") != "openshell" or data.get("backend") != "landlock":
        raise RuntimeError(
            f"Unexpected openshell-dump header: target={data.get('target')!r}, "
            f"backend={data.get('backend')!r} (expected 'openshell', 'landlock')"
        )
    return data, binary_sha256


def _real_rust_unavailable_error(probe: dict[str, Any]) -> RuntimeError:
    reason = probe["reason"]
    host = probe["host_system"]
    fmt = probe["binary_format"]
    if reason == "linux_elf_on_darwin_fallback":
        return RuntimeError(
            f"Cannot execute openshell-dump natively on {host}: discovered binary is a "
            f"Linux ELF executable ({reason}). Run on Linux (e.g. inside Linux VM/container) "
            f"or use execution_mode='auto'/'mirror'."
        )
    return RuntimeError(
        f"Real upstream openshell-dump binary unavailable on {host} "
        f"(format={fmt}, reason={reason}). Build targets/.build/bin/openshell-dump, "
        f"set {_OPENSHELL_DUMP_ENV}, or use execution_mode='auto'/'mirror'."
    )


def _mirror_outcome_label(profile: ExtractedLandlockProfile) -> str:
    if profile.enforced:
        return "prepared_not_enforced"
    if profile.fatal_error is None:
        return "no_paths_fail_open"
    for skip in profile.skipped_paths:
        if skip.fatal:
            if skip.reason == "unsafe_symlink":
                return "fatal_unsafe_symlink"
            return f"fatal_hard_requirement_{skip.reason}"
    if "zero valid paths" in profile.fatal_error:
        return "error_zero_valid_paths"
    return "fatal_error"


def _extract_openshell_landlock_real_rust(
    config: OpenShellPolicyConfig,
    *,
    openshell_root: Path,
    commit_sha: str,
    binary_path: Path | None,
    runner: OpenShellDumpRunner | None,
    policy_yaml: str | None = None,
) -> TargetExtractionResult:
    payload = build_openshell_dump_request(config, policy_yaml=policy_yaml)
    resp, binary_sha256 = _invoke_openshell_dump(
        payload=payload,
        binary_path=binary_path,
        runner=runner,
    )

    abi_version = int(resp["abi_version"])
    compatibility = str(resp.get("compatibility", config.compatibility))
    raw_path_open_mode = str(resp.get("path_open_mode", config.path_open_mode))
    normalized_open_mode = (
        "privileged" if raw_path_open_mode in ("root", "privileged", "") else raw_path_open_mode
    )
    ruleset_applied = bool(resp["ruleset_applied"])
    handled_access_fs = int(resp["handled_access_fs"])
    raw_handled_flags = resp.get("handled_access_flags")
    if isinstance(raw_handled_flags, list):
        handled_access_flags = [str(f) for f in raw_handled_flags]
    else:
        handled_access_flags = AccessFs(handled_access_fs).flag_names()

    rules: list[LandlockRule] = []
    for idx, item in enumerate(resp.get("rules") or []):
        mask = int(item["access_mask"])
        raw_flags = item.get("access_flags")
        flags = (
            [str(f) for f in raw_flags]
            if isinstance(raw_flags, list)
            else AccessFs(mask).flag_names()
        )
        rules.append(
            LandlockRule(
                configured_path=str(item["configured_path"]),
                resolved_path=str(item["resolved_path"]),
                access_mask=mask,
                access_flags=flags,
                mode=str(item["mode"]),
                target_kind=str(item.get("target_kind", "directory")),
                followed_symlinks=[str(s) for s in (item.get("followed_symlinks") or [])],
                order=int(item.get("order", idx)),
            )
        )

    skipped_paths: list[LandlockSkippedPath] = [
        LandlockSkippedPath(
            configured_path=str(item["configured_path"]),
            mode=str(item["mode"]),
            reason=str(item["reason"]),
            fatal=bool(item.get("fatal", False)),
            detail=(str(item["detail"]) if item.get("detail") is not None else None),
        )
        for item in (resp.get("skipped_paths") or [])
    ]

    outcome = str(resp.get("outcome", "prepared_not_enforced" if ruleset_applied else "unknown"))
    fatal_error: str | None = None
    if not ruleset_applied and outcome != "no_paths_fail_open":
        fatal_skip = next((s for s in skipped_paths if s.fatal), None)
        if fatal_skip is not None and fatal_skip.detail:
            fatal_error = fatal_skip.detail
        else:
            fatal_error = outcome

    profile = ExtractedLandlockProfile(
        abi_version=abi_version,
        compatibility=compatibility,
        path_open_mode=normalized_open_mode,
        handled_access_fs=handled_access_fs,
        handled_access_flags=handled_access_flags,
        rules=rules,
        skipped_paths=skipped_paths,
        enforced=ruleset_applied,
        fatal_error=fatal_error,
        include_workdir=config.include_workdir,
        workdir=config.workdir,
    )

    provenance: list[SourceProvenance] = [
        SourceProvenance(
            file=".build/bin/openshell-dump",
            symbol="linux_planner::dump_landlock_plan",
            note=(
                f"Executed unmodified upstream openshell-dump Rust binary "
                f"(sha256={binary_sha256[:16]}); landlock_restrict_self never invoked"
            ),
        )
    ]
    source_facts: dict[str, Any] = {}
    landlock_rs = (
        openshell_root
        / "crates"
        / "openshell-sandbox"
        / "src"
        / "sandbox"
        / "linux"
        / "landlock.rs"
    )
    policy_rs = openshell_root / "crates" / "openshell-core" / "src" / "policy.rs"
    if landlock_rs.is_file():
        source_facts, src_prov = inspect_openshell_landlock_source(landlock_rs)
        provenance.extend(src_prov)
    if policy_rs.is_file():
        provenance.append(
            SourceProvenance(
                file="crates/openshell-core/src/policy.rs",
                start_line=23,
                end_line=97,
                symbol="FilesystemPolicy / LandlockCompatibility",
                note="Runtime policy schema with read_only, read_write, include_workdir, compatibility",
            )
        )

    raw_artifact = json.dumps(resp, indent=2)

    return TargetExtractionResult(
        target="openshell",
        commit_sha=commit_sha,
        backend="landlock",
        extraction_method="rust-upstream-binary-invocation",
        raw_artifact=raw_artifact,
        landlock=profile,
        provenance=provenance,
        metadata={
            "compiler_execution_mode": "real_upstream_rust",
            "upstream_driver": "openshell-dump",
            "upstream_binary_sha256": binary_sha256,
            "upstream_runner_injected": runner is not None,
            "ruleset_applied": ruleset_applied,
            "outcome": outcome,
            "upstream_path_open_mode": raw_path_open_mode,
            "upstream_kernel_availability": resp.get("upstream_kernel_availability"),
            "upstream_prepare_outcome": resp.get("upstream_prepare_outcome"),
            "source_facts": source_facts,
            "input_policy": {
                "read_only": list(config.read_only),
                "read_write": list(config.read_write),
                "include_workdir": config.include_workdir,
                "workdir": config.workdir,
                "compatibility": config.compatibility,
                "path_open_mode": config.path_open_mode,
                "abi_version": config.abi_version,
            },
        },
    )


def _extract_openshell_landlock_mirror(
    config: OpenShellPolicyConfig,
    *,
    openshell_root: Path,
    commit_sha: str,
    fallback_reason: str | None = None,
    discovered_binary_format: str | None = None,
    discovered_binary_sha256: str | None = None,
) -> TargetExtractionResult:
    landlock_rs = (
        openshell_root
        / "crates"
        / "openshell-sandbox"
        / "src"
        / "sandbox"
        / "linux"
        / "landlock.rs"
    )
    policy_rs = openshell_root / "crates" / "openshell-core" / "src" / "policy.rs"

    source_facts, provenance = inspect_openshell_landlock_source(landlock_rs)
    if policy_rs.is_file():
        provenance.append(
            SourceProvenance(
                file="crates/openshell-core/src/policy.rs",
                start_line=23,
                end_line=97,
                symbol="FilesystemPolicy / LandlockCompatibility",
                note="Runtime policy schema with read_only, read_write, include_workdir, compatibility",
            )
        )

    profile = compile_landlock_policy(
        read_only=config.read_only,
        read_write=config.read_write,
        include_workdir=config.include_workdir,
        workdir=config.workdir,
        compatibility=config.compatibility,
        path_open_mode=config.path_open_mode,
        abi_version=config.abi_version,
        euid=config.euid,
        mutable_dirs=config.mutable_dirs,
        immutable_dirs=config.immutable_dirs,
    )

    raw_artifact = json.dumps(
        {
            "abi_version": profile.abi_version,
            "compatibility": profile.compatibility,
            "path_open_mode": profile.path_open_mode,
            "handled_access_fs": hex(profile.handled_access_fs),
            "rules": [
                {
                    "path": r.resolved_path,
                    "mode": r.mode,
                    "access_fs": hex(r.access_mask),
                    "flags": r.access_flags,
                }
                for r in profile.rules
            ],
            "skipped_paths": [s.to_dict() for s in profile.skipped_paths],
            "enforced": profile.enforced,
            "fatal_error": profile.fatal_error,
        },
        indent=2,
    )

    metadata: dict[str, Any] = {
        "compiler_execution_mode": "python_mirror",
        "upstream_driver": None,
        "ruleset_applied": profile.enforced,
        "outcome": _mirror_outcome_label(profile),
        "source_facts": source_facts,
        "input_policy": {
            "read_only": list(config.read_only),
            "read_write": list(config.read_write),
            "include_workdir": config.include_workdir,
            "workdir": config.workdir,
            "compatibility": config.compatibility,
            "path_open_mode": config.path_open_mode,
            "abi_version": config.abi_version,
        },
    }
    if fallback_reason is not None:
        metadata["fallback_reason"] = fallback_reason
    if discovered_binary_format is not None:
        metadata["discovered_binary_format"] = discovered_binary_format
    if discovered_binary_sha256 is not None:
        metadata["discovered_binary_sha256"] = discovered_binary_sha256

    return TargetExtractionResult(
        target="openshell",
        commit_sha=commit_sha,
        backend="landlock",
        extraction_method="source-grounded-landlock-compiler",
        raw_artifact=raw_artifact,
        landlock=profile,
        provenance=provenance,
        metadata=metadata,
    )


def extract_openshell_landlock(
    config: OpenShellPolicyConfig,
    *,
    target_dir: str | Path | None = None,
    targets_root: str | Path | None = None,
    execution_mode: ExecutionMode = "auto",
    binary_path: str | Path | None = None,
    runner: OpenShellDumpRunner | None = None,
    policy_yaml: str | None = None,
) -> TargetExtractionResult:
    """Extract a compiled Landlock profile for an OpenShell policy configuration.

    In `execution_mode="auto"` (default), executes the real compiled upstream
    `openshell-dump` binary whenever a host-compatible executable exists (or
    when `runner` is injected), cleanly falling back to `"python_mirror"` when
    the binary is absent or built for a different host OS (e.g. Linux ELF on
    Darwin).
    """
    _validate_execution_mode(execution_mode)
    openshell_root, commit_sha = _resolve_openshell_target(
        target_dir, targets_root=targets_root
    )

    if execution_mode in ("auto", "real_rust"):
        if runner is not None:
            resolved_bin = Path(binary_path) if binary_path is not None else None
            return _extract_openshell_landlock_real_rust(
                config,
                openshell_root=openshell_root,
                commit_sha=commit_sha,
                binary_path=resolved_bin,
                runner=runner,
                policy_yaml=policy_yaml,
            )

        has_synthetic_overrides = (
            config.euid is not None
            or config.mutable_dirs is not None
            or config.immutable_dirs is not None
        )
        if has_synthetic_overrides:
            if execution_mode == "real_rust":
                raise RuntimeError(
                    "openshell-dump executes against the live host filesystem and does "
                    "not support synthetic euid/mutable_dirs/immutable_dirs overrides"
                )
            return _extract_openshell_landlock_mirror(
                config,
                openshell_root=openshell_root,
                commit_sha=commit_sha,
                fallback_reason="synthetic_fs_override_requires_mirror",
            )

        probe = probe_openshell_dump_binary(
            targets_root=targets_root,
            target_dir=target_dir,
            binary_path=binary_path,
        )
        if probe["compatible"]:
            return _extract_openshell_landlock_real_rust(
                config,
                openshell_root=openshell_root,
                commit_sha=commit_sha,
                binary_path=probe["candidate_path"],
                runner=None,
                policy_yaml=policy_yaml,
            )
        if execution_mode == "real_rust":
            raise _real_rust_unavailable_error(probe)
        return _extract_openshell_landlock_mirror(
            config,
            openshell_root=openshell_root,
            commit_sha=commit_sha,
            fallback_reason=probe["reason"],
            discovered_binary_format=probe["binary_format"],
            discovered_binary_sha256=probe["sha256"],
        )

    return _extract_openshell_landlock_mirror(
        config,
        openshell_root=openshell_root,
        commit_sha=commit_sha,
    )


def differential_check_openshell(
    config: OpenShellPolicyConfig,
    *,
    target_dir: str | Path | None = None,
    targets_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    runner: OpenShellDumpRunner | None = None,
    policy_yaml: str | None = None,
) -> dict[str, Any]:
    """Compare real upstream Rust `openshell-dump` output against the Python mirror."""
    real = extract_openshell_landlock(
        config,
        target_dir=target_dir,
        targets_root=targets_root,
        execution_mode="real_rust",
        binary_path=binary_path,
        runner=runner,
        policy_yaml=policy_yaml,
    )
    mirror = extract_openshell_landlock(
        config,
        target_dir=target_dir,
        targets_root=targets_root,
        execution_mode="mirror",
    )
    assert real.landlock is not None and mirror.landlock is not None
    r_ll = real.landlock
    m_ll = mirror.landlock

    def _rule_tuples(ll: ExtractedLandlockProfile, *, effective_only: bool) -> list[tuple[str, str, str, str, int]]:
        if effective_only and not ll.enforced:
            return []
        return [
            (r.configured_path, r.resolved_path, r.mode, r.target_kind, r.access_mask)
            for r in ll.rules
        ]

    def _norm_reason(reason: str) -> str:
        return "not_dir" if reason == "not_a_directory" else reason

    def _skip_tuples(ll: ExtractedLandlockProfile) -> list[tuple[str, str, str, bool]]:
        return [
            (s.configured_path, s.mode, _norm_reason(s.reason), s.fatal)
            for s in ll.skipped_paths
        ]

    real_rules_raw = _rule_tuples(r_ll, effective_only=False)
    mirror_rules_raw = _rule_tuples(m_ll, effective_only=False)
    real_rules_eff = _rule_tuples(r_ll, effective_only=True)
    mirror_rules_eff = _rule_tuples(m_ll, effective_only=True)
    real_skips = _skip_tuples(r_ll)
    mirror_skips = _skip_tuples(m_ll)

    abi_match = r_ll.abi_version == m_ll.abi_version
    applied_match = r_ll.enforced == m_ll.enforced
    handled_match = r_ll.handled_access_fs == m_ll.handled_access_fs
    fatal_match = (r_ll.fatal_error is not None) == (m_ll.fatal_error is not None)
    eff_rules_match = real_rules_eff == mirror_rules_eff
    skips_match = real_skips == mirror_skips

    return {
        "backend": "landlock",
        "real_execution_mode": real.metadata["compiler_execution_mode"],
        "mirror_execution_mode": mirror.metadata["compiler_execution_mode"],
        "upstream_driver": real.metadata.get("upstream_driver"),
        "upstream_binary_sha256": real.metadata.get("upstream_binary_sha256"),
        "real_outcome": real.metadata.get("outcome"),
        "mirror_outcome": mirror.metadata.get("outcome"),
        "upstream_prepare_outcome": real.metadata.get("upstream_prepare_outcome"),
        "abi_version_match": abi_match,
        "ruleset_applied_match": applied_match,
        "real_ruleset_applied": r_ll.enforced,
        "mirror_ruleset_applied": m_ll.enforced,
        "handled_access_fs_match": handled_match,
        "real_handled_access_fs": r_ll.handled_access_fs,
        "mirror_handled_access_fs": m_ll.handled_access_fs,
        "fatal_state_match": fatal_match,
        "raw_rules_match": real_rules_raw == mirror_rules_raw,
        "effective_rules_match": eff_rules_match,
        "only_in_real_rules": sorted(set(real_rules_eff) - set(mirror_rules_eff)),
        "only_in_mirror_rules": sorted(set(mirror_rules_eff) - set(real_rules_eff)),
        "skipped_paths_match": skips_match,
        "real_skipped_paths": [s.to_dict() for s in r_ll.skipped_paths],
        "mirror_skipped_paths": [s.to_dict() for s in m_ll.skipped_paths],
        "exact_semantic_parity": (
            abi_match
            and applied_match
            and handled_match
            and fatal_match
            and eff_rules_match
            and skips_match
        ),
    }


def extract_openshell_baseline(
    root_dir: str | Path,
    *,
    abi_version: int = OPENSHELL_REQUIRED_ABI,
    target_dir: str | Path | None = None,
) -> TargetExtractionResult:
    """Extract OpenShell's capability-free Landlock baseline for `root_dir`."""
    openshell_root, commit_sha = _resolve_openshell_target(target_dir)
    landlock_rs = (
        openshell_root
        / "crates"
        / "openshell-sandbox"
        / "src"
        / "sandbox"
        / "linux"
        / "landlock.rs"
    )
    source_facts, provenance = inspect_openshell_landlock_source(landlock_rs)
    profile = compile_capability_free_baseline(root_dir, abi_version=abi_version)
    raw_artifact = json.dumps(profile.to_dict(), indent=2)
    return TargetExtractionResult(
        target="openshell",
        commit_sha=commit_sha,
        backend="landlock",
        extraction_method="source-grounded-landlock-baseline",
        raw_artifact=raw_artifact,
        landlock=profile,
        provenance=provenance,
        metadata={
            "source_facts": source_facts,
            "root_dir": str(root_dir),
        },
    )
