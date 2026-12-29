"""Rights normalization for a single extracted Landlock layer."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import PurePosixPath
from typing import Iterable

from sandbox_verify.extractors.ast_types import ExtractedLandlockProfile, LandlockRule
from sandbox_verify.extractors.landlock_extractor import (
    AccessFs,
    _OpenPathFailure,
    _resolve_policy_path_on_fs,
    _workload_can_modify_directory,
    tailor_access_for_target,
)

from .diagnostics import (
    HardeningConfig,
    HardeningDiagnostic,
    HardeningResult,
    PathLike,
    absolute,
    covers,
)

_CREATE = AccessFs.MAKE_REG | AccessFs.MAKE_DIR | AccessFs.MAKE_SYM


@dataclass
class _Obligations:
    ancestors: set[str] = field(default_factory=set)
    protected: set[str] = field(default_factory=set)
    diagnostics: list[HardeningDiagnostic] = field(default_factory=list)


def _unsafe_link(rule: LandlockRule, mutable: set[str]) -> bool:
    # The recorded link may already have disappeared from the current tree.
    for link in rule.followed_symlinks:
        source = PurePosixPath(link.split(" -> ", 1)[0])
        if any(_workload_can_modify_directory(str(p), mutable_dirs=mutable)
               for p in source.parents):
            return True
    try:
        _resolve_policy_path_on_fs(rule.configured_path, mutable_dirs=mutable)
    except _OpenPathFailure as exc:
        return exc.reason in ("unsafe_symlink", "symlink_loop")
    return False


def _nearest_directory(path: str, mutable: set[str]) -> str | None:
    for parent in PurePosixPath(path).parents:
        try:
            resolved, kind, _ = _resolve_policy_path_on_fs(str(parent), mutable_dirs=mutable)
        except _OpenPathFailure as exc:
            if exc.reason == "not_found":
                continue
            return None
        return resolved if kind == "directory" else None
    return None


def _prepare(
    profile: ExtractedLandlockProfile,
    protected_paths: Iterable[PathLike],
    missing_deny_paths: Iterable[PathLike],
    mutable: set[str],
) -> _Obligations:
    obligations = _Obligations()
    diagnostics = obligations.diagnostics
    if not profile.enforced or profile.fatal_error:
        diagnostics.append(HardeningDiagnostic(
            "H-LL-1", "error", "N8", "Input layer is unavailable.",
            {"reason": profile.fatal_error},
        ))
    if profile.include_workdir and not (profile.workdir or "").startswith("/"):
        diagnostics.append(HardeningDiagnostic(
            "UNBOUND_WORKDIR", "error", "N1", "Implicit workdir grant lacks an absolute root."
        ))
    for rule in profile.rules:
        if _unsafe_link(rule, mutable):
            diagnostics.append(HardeningDiagnostic(
                "H-LL-3", "error", "N4", "Rule traverses an unsafe symbolic link.",
                {"path": rule.configured_path, "links": list(rule.followed_symlinks)},
            ))
    unavailable = {absolute(p): "not_found" for p in missing_deny_paths}
    for skipped in profile.skipped_paths:
        if skipped.reason in ("unsafe_symlink", "symlink_loop"):
            diagnostics.append(HardeningDiagnostic(
                "H-LL-3", "error", "N4", "Unsafe symbolic link in skipped input.",
                {"path": skipped.configured_path, "lookup": skipped.reason},
            ))
        elif skipped.mode == "read_only" or skipped.fatal:
            try:
                name = absolute(skipped.configured_path)
            except ValueError:
                diagnostics.append(HardeningDiagnostic(
                    "H-LL-2", "error", "N4", "Skipped path has no valid absolute name.",
                    {"path": skipped.configured_path, "lookup": skipped.reason},
                ))
            else:
                unavailable[name] = skipped.reason
    for path in protected_paths:
        name = absolute(path)
        try:
            resolved, _, _ = _resolve_policy_path_on_fs(name, mutable_dirs=mutable)
        except _OpenPathFailure as exc:
            unavailable[name] = exc.reason
        else:
            obligations.protected.add(resolved)
    for name, reason in sorted(unavailable.items()):
        ancestor = _nearest_directory(name, mutable)
        if ancestor:
            obligations.ancestors.add(ancestor)
        diagnostics.append(HardeningDiagnostic(
            "H-LL-3" if reason == "unsafe_symlink" else "H-LL-2", "error", "N4",
            "Cannot attach a mandatory path rule. Reject this plan.",
            {"path": name, "lookup": reason, "ancestor": ancestor},
        ))
    return obligations


def _lower(
    profile: ExtractedLandlockProfile,
    abi: int,
    config: HardeningConfig,
    obligations: _Obligations,
) -> tuple[ExtractedLandlockProfile, list[HardeningDiagnostic], list[str]]:
    supported = AccessFs.from_all(abi)
    handled = profile.handled_access & supported
    if config.enforce_landlock_refer and abi >= 2:
        handled |= AccessFs.REFER
    if abi >= 3:
        handled |= AccessFs.TRUNCATE
    if config.guard_nonexistent_targets and obligations.ancestors:
        handled |= _CREATE
    if obligations.protected:
        handled |= AccessFs.from_write(abi)
    diagnostics = []
    applied = []
    if handled != profile.handled_access or abi != profile.abi_version:
        applied.append("H-LL-1")
        diagnostics.append(HardeningDiagnostic(
            "H-LL-1", "info", "N8", "Normalized handled rights to the target ABI.",
            {"abi": abi, "before": profile.handled_access_fs, "after": int(handled)},
        ))
    rules = []
    for rule in profile.rules:
        path = absolute(rule.resolved_path)
        # Enabling handling for a right must not activate an invalid old grant.
        original = rule.access & profile.handled_access
        mask = tailor_access_for_target(original & handled, rule.target_kind, abi)
        if mask != rule.access:
            diagnostics.append(HardeningDiagnostic(
                "H-LL-1", "warning", "N8", "Trimmed unsupported or inapplicable rights.",
                {"path": path, "before": rule.access_mask, "after": int(mask)},
            ))
            if "H-LL-1" not in applied:
                applied.append("H-LL-1")
        # PathBeneath grants in one layer are additive. Tighten every covering
        # grant even if there is no rule on the nearest directory itself.
        remove = AccessFs.NONE
        if config.guard_nonexistent_targets and rule.target_kind == "directory":
            if any(covers(path, parent) for parent in obligations.ancestors):
                remove |= _CREATE
        if any(covers(path, p) or covers(p, path) for p in obligations.protected):
            remove |= AccessFs.from_write(abi)
        if mask & remove:
            diagnostics.append(HardeningDiagnostic(
                "H-LL-2", "warning", "N4", "Restricted a covering grant, including siblings.",
                {"path": path, "removed": (mask & remove).flag_names()},
            ))
            if "H-LL-2" not in applied:
                applied.append("H-LL-2")
            mask &= ~remove
        if mask:
            rules.append(replace(rule, access_mask=int(mask), access_flags=mask.flag_names(),
                                 order=len(rules)))
    fatal = profile.fatal_error or next(
        (d.message for d in obligations.diagnostics if d.severity == "error"), None
    )
    normalized = replace(
        profile, abi_version=abi, handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(), rules=rules,
        enforced=profile.enforced and not fatal, fatal_error=fatal,
    )
    return normalized, diagnostics, applied


def harden_landlock(
    profile: ExtractedLandlockProfile,
    protected_paths: Iterable[PathLike] = (),
    *,
    missing_deny_paths: Iterable[PathLike] = (),
    mutable_dirs: Iterable[PathLike] = (),
    abi_version: int | None = None,
    config: HardeningConfig = HardeningConfig(),
) -> HardeningResult:
    """Check rule objects against the target ABI and observed path metadata.

    Explicit protected paths are mandatory write restrictions. A failed input
    layer stays failed. A diagnostic tightening never substitutes for installation.
    """
    abi = profile.abi_version if abi_version is None else abi_version
    if not 1 <= abi <= 5:
        raise ValueError("This extractor models Landlock ABIs 1 through 5")
    mutable = {absolute(p) for p in mutable_dirs}
    mutable.update(absolute(r.resolved_path) for r in profile.rules
                   if r.target_kind == "directory" and r.access & AccessFs.from_write(abi))
    obligations = _prepare(profile, protected_paths, missing_deny_paths, mutable)
    if profile.compatibility == "hard_requirement" and profile.abi_version > abi:
        obligations.diagnostics.append(HardeningDiagnostic(
            "H-LL-1", "error", "N8", "Target ABI is below the mandatory baseline.",
            {"requested": profile.abi_version, "available": abi},
        ))
    lowered, diagnostics, applied = _lower(profile, abi, config, obligations)
    if any(r.access_mask & ~lowered.handled_access_fs for r in lowered.rules):
        raise ValueError("Rule exceeds the handled set")
    repeated, _, _ = _lower(lowered, abi, config, obligations)
    if repeated != lowered:
        raise ValueError("Landlock normalization did not reach a fixed point")
    return HardeningResult("landlock", lowered, lowered.to_dict(),
                           obligations.diagnostics + diagnostics, applied, True)
