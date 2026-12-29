"""Linux Landlock policy compiler extractor grounded in OpenShell's `landlock.rs`.

Implements exact Landlock ABI v1-v5 `AccessFs` bitmasks (`EXECUTE` through
`IOCTL_DEV`, including ABI v2 `REFER` and ABI v3 `TRUNCATE`), inode-type
access tailoring (`access_for_path_fd`), symlink traversal validation beneath
workload-modifiable directories (`open_policy_path`), `best_effort` vs
`hard_requirement` and `privileged` vs `current_user` missing-path semantics,
and capability-free baseline enumeration.
"""

from __future__ import annotations

import errno
import os
from pathlib import Path
import posixpath
import stat
from typing import Any, Mapping, Sequence

from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    LandlockSkippedPath,
    SourceProvenance,
)

OPENSHELL_REQUIRED_ABI = 3
OPENSHELL_PRIVATE_ROOT = ".openshell"
MAX_SYMLINK_HOPS = 40


def normalize_policy_path(path: str) -> str:
    """Lexically normalize a POSIX policy path (no filesystem/symlink resolution)."""
    if not path:
        return path
    if not path.startswith("/"):
        return path
    norm = posixpath.normpath(path)
    # POSIX allows leading '//' to be preserved by normpath; collapse to '/'.
    while norm.startswith("//"):
        norm = norm[1:]
    return norm


def tailor_access_for_target(
    requested: AccessFs,
    target_kind: str,
    abi: int = OPENSHELL_REQUIRED_ABI,
) -> AccessFs:
    """Mirror `access_for_path_fd` (`landlock.rs:761-771`).

    Directory targets retain all requested rights (including `REFER`,
    `READ_DIR`, `REMOVE_*`, `MAKE_*`). Non-directories (regular files, device
    nodes, FIFOs, sockets) are masked by `AccessFs::from_file(abi)`.
    """
    if target_kind == "directory":
        return requested
    return requested & AccessFs.from_file(abi)


def _classify_stat_mode(mode: int) -> str:
    if stat.S_ISDIR(mode):
        return "directory"
    if stat.S_ISREG(mode):
        return "file"
    if stat.S_ISCHR(mode) or stat.S_ISBLK(mode):
        return "device"
    return "other"


def _workload_can_modify_directory(
    dir_path: str,
    *,
    euid: int | None = None,
    mutable_dirs: set[str] | None = None,
    immutable_dirs: set[str] | None = None,
) -> bool:
    """Mirror `workload_can_modify_directory` (`landlock.rs:787-799`).

    A directory is considered workload-modifiable if the workload UID owns it
    (owners can `chmod`) or holds effective write permission.
    """
    norm = normalize_policy_path(dir_path)
    if immutable_dirs is not None and norm in immutable_dirs:
        return False
    if mutable_dirs is not None and norm in mutable_dirs:
        return True
    try:
        st = os.lstat(norm)
    except OSError:
        return True
    effective_uid = os.geteuid() if euid is None else euid
    if st.st_uid == effective_uid:
        return True
    return os.access(norm, os.W_OK)


def _path_components(path: str) -> list[str]:
    parts: list[str] = []
    for part in path.split("/"):
        if part == "" or part == ".":
            continue
        parts.append(part)
    return parts


class _OpenPathFailure(Exception):
    def __init__(self, reason: str, detail: str, *, always_fatal: bool = False) -> None:
        self.reason = reason
        self.detail = detail
        self.always_fatal = always_fatal
        super().__init__(detail)


def _resolve_policy_path_on_fs(
    raw_path: str,
    *,
    euid: int | None = None,
    mutable_dirs: set[str] | None = None,
    immutable_dirs: set[str] | None = None,
) -> tuple[str, str, list[str]]:
    """Mirror `open_policy_path` (`landlock.rs:813-858`) on the live filesystem.

    Returns `(resolved_path, target_kind, followed_symlinks)`.
    Raises `_OpenPathFailure` on non-absolute paths, mutable symlinks, ENOENT,
    EACCES, ENOTDIR, or ELOOP.
    """
    if not raw_path.startswith("/"):
        raise _OpenPathFailure(
            "relative_path",
            f"Landlock policy paths must be absolute: {raw_path}",
        )

    current_dir = "/"
    mutable_ancestor = _workload_can_modify_directory(
        current_dir,
        euid=euid,
        mutable_dirs=mutable_dirs,
        immutable_dirs=immutable_dirs,
    )
    pending = _path_components(raw_path)
    symlinks_seen = 0
    followed_symlinks: list[str] = []

    while pending:
        comp = pending.pop(0)
        if comp == "..":
            current_dir = posixpath.dirname(current_dir)
            mutable_ancestor = mutable_ancestor or _workload_can_modify_directory(
                current_dir,
                euid=euid,
                mutable_dirs=mutable_dirs,
                immutable_dirs=immutable_dirs,
            )
            continue

        candidate = "/" + comp if current_dir == "/" else f"{current_dir}/{comp}"
        try:
            st = os.lstat(candidate)
        except OSError as exc:
            err_no = exc.errno
            if err_no == errno.ENOENT:
                raise _OpenPathFailure("not_found", f"path does not exist: {raw_path}") from exc
            if err_no in (errno.EACCES, errno.EPERM):
                raise _OpenPathFailure("permission_denied", f"permission denied: {raw_path}") from exc
            if err_no == errno.ENOTDIR:
                raise _OpenPathFailure(
                    "not_dir", f"path component is not a directory: {raw_path}"
                ) from exc
            if err_no == errno.ENAMETOOLONG:
                raise _OpenPathFailure("name_too_long", f"path name too long: {raw_path}") from exc
            raise _OpenPathFailure("io_error", f"unexpected error opening {raw_path}: {exc}") from exc

        if stat.S_ISLNK(st.st_mode):
            # Mirror `landlock.rs:828-830`: symlink beneath ANY mutable ancestor is fatal.
            if mutable_ancestor:
                raise _OpenPathFailure(
                    "unsafe_symlink",
                    f"Landlock policy path traverses a symlink beneath a workload-modifiable directory: {raw_path}",
                    always_fatal=True,
                )
            symlinks_seen += 1
            if symlinks_seen > MAX_SYMLINK_HOPS:
                raise _OpenPathFailure(
                    "symlink_loop", f"too many symlink levels: {raw_path}"
                )
            try:
                link_target = os.readlink(candidate)
            except OSError as exc:
                raise _OpenPathFailure("io_error", f"readlink failed on {candidate}: {exc}") from exc
            followed_symlinks.append(f"{candidate} -> {link_target}")
            if link_target.startswith("/"):
                current_dir = "/"
                mutable_ancestor = mutable_ancestor or _workload_can_modify_directory(
                    current_dir,
                    euid=euid,
                    mutable_dirs=mutable_dirs,
                    immutable_dirs=immutable_dirs,
                )
            pending = _path_components(link_target) + pending
            continue

        if stat.S_ISDIR(st.st_mode):
            mutable_ancestor = mutable_ancestor or _workload_can_modify_directory(
                candidate,
                euid=euid,
                mutable_dirs=mutable_dirs,
                immutable_dirs=immutable_dirs,
            )
            current_dir = candidate
            continue

        if not pending:
            return candidate, _classify_stat_mode(st.st_mode), followed_symlinks

        raise _OpenPathFailure(
            "not_dir", f"path component is not a directory: {candidate}"
        )

    return current_dir, "directory", followed_symlinks


def compile_landlock_policy(
    *,
    read_only: Sequence[str] = (),
    read_write: Sequence[str] = (),
    include_workdir: bool = False,
    workdir: str | None = None,
    compatibility: str = "best_effort",
    path_open_mode: str = "privileged",
    abi_version: int = OPENSHELL_REQUIRED_ABI,
    euid: int | None = None,
    mutable_dirs: set[str] | None = None,
    immutable_dirs: set[str] | None = None,
) -> ExtractedLandlockProfile:
    """Compile an OpenShell-style Landlock policy against the local filesystem.

    Mirrors `prepare_with_path_open_mode` in
    `targets/openshell/crates/openshell-sandbox/src/sandbox/linux/landlock.rs`.
    """
    if compatibility not in ("best_effort", "hard_requirement"):
        raise ValueError(
            f"Invalid Landlock compatibility {compatibility!r}; "
            "expected 'best_effort' or 'hard_requirement'"
        )
    if path_open_mode not in ("privileged", "current_user"):
        raise ValueError(
            f"Invalid path_open_mode {path_open_mode!r}; "
            "expected 'privileged' or 'current_user'"
        )

    ro_paths = [normalize_policy_path(p) for p in read_only]
    rw_paths = [normalize_policy_path(p) for p in read_write]

    if include_workdir and workdir is not None:
        norm_workdir = normalize_policy_path(workdir)
        if norm_workdir not in rw_paths:
            rw_paths.append(norm_workdir)

    access_all = AccessFs.from_all(abi_version)
    access_read = AccessFs.from_read(abi_version)

    # Empty read_only and read_write -> no-op (`landlock.rs:242-244`).
    if not ro_paths and not rw_paths:
        return ExtractedLandlockProfile(
            abi_version=abi_version,
            compatibility=compatibility,
            path_open_mode=path_open_mode,
            handled_access_fs=0,
            handled_access_flags=[],
            rules=[],
            skipped_paths=[],
            enforced=False,
            fatal_error=None,
            include_workdir=include_workdir,
            workdir=workdir,
        )

    rules: list[LandlockRule] = []
    skipped: list[LandlockSkippedPath] = []
    fatal_error: str | None = None

    def process_entries(entries: list[str], mode: str, requested_access: AccessFs) -> bool:
        nonlocal fatal_error
        for cfg_path in entries:
            try:
                resolved, kind, followed = _resolve_policy_path_on_fs(
                    cfg_path,
                    euid=euid,
                    mutable_dirs=mutable_dirs,
                    immutable_dirs=immutable_dirs,
                )
            except _OpenPathFailure as fail:
                if fail.always_fatal:
                    skipped.append(
                        LandlockSkippedPath(
                            configured_path=cfg_path,
                            mode=mode,
                            reason=fail.reason,
                            fatal=True,
                            detail=fail.detail,
                        )
                    )
                    fatal_error = fail.detail
                    return False

                # `PathOpenMode::CurrentUser` always skips ordinary missing/inaccessible paths.
                if path_open_mode == "current_user" or compatibility == "best_effort":
                    skipped.append(
                        LandlockSkippedPath(
                            configured_path=cfg_path,
                            mode=mode,
                            reason=fail.reason,
                            fatal=False,
                            detail=fail.detail,
                        )
                    )
                    continue

                # `PathOpenMode::Privileged` + `HardRequirement`: fatal!
                skipped.append(
                    LandlockSkippedPath(
                        configured_path=cfg_path,
                        mode=mode,
                        reason=fail.reason,
                        fatal=True,
                        detail=fail.detail,
                    )
                )
                fatal_error = (
                    f"Landlock path unavailable in hard_requirement mode: "
                    f"{cfg_path} ({fail.reason}): {fail.detail}"
                )
                return False

            allowed = tailor_access_for_target(requested_access, kind, abi_version)
            rules.append(
                LandlockRule(
                    configured_path=cfg_path,
                    resolved_path=resolved,
                    access_mask=int(allowed),
                    access_flags=allowed.flag_names(),
                    mode=mode,
                    target_kind=kind,
                    followed_symlinks=followed,
                    order=len(rules),
                )
            )
        return True

    ok = process_entries(ro_paths, "read_only", access_read)
    if ok:
        ok = process_entries(rw_paths, "read_write", access_all)

    if ok and not rules:
        total_paths = len(ro_paths) + len(rw_paths)
        fatal_error = (
            f"Landlock ruleset has zero valid paths — all {total_paths} path(s) "
            "failed to open. Refusing to continue without filesystem restrictions."
        )
        ok = False

    return ExtractedLandlockProfile(
        abi_version=abi_version,
        compatibility=compatibility,
        path_open_mode=path_open_mode,
        handled_access_fs=int(access_all),
        handled_access_flags=access_all.flag_names(),
        rules=rules if ok else [],
        skipped_paths=skipped,
        enforced=ok,
        fatal_error=fatal_error,
        include_workdir=include_workdir,
        workdir=workdir,
    )


def compile_capability_free_baseline(
    root_dir: str | Path,
    *,
    abi_version: int = OPENSHELL_REQUIRED_ABI,
) -> ExtractedLandlockProfile:
    """Mirror `prepare_capability_free_baseline_at` (`landlock.rs:146-225`).

    Enumerates immediate entries under `root_dir`, omitting `.openshell` and
    any root-level symlinks (opened with `O_NOFOLLOW`), and rejects a symlink
    or non-directory `.openshell`.
    """
    root = Path(root_dir)
    access_all = AccessFs.from_all(abi_version)
    if abi_version < OPENSHELL_REQUIRED_ABI:
        return ExtractedLandlockProfile(
            abi_version=abi_version,
            compatibility="hard_requirement",
            path_open_mode="current_user",
            handled_access_fs=int(access_all),
            handled_access_flags=access_all.flag_names(),
            rules=[],
            enforced=False,
            fatal_error=(
                f"Landlock ABI v{OPENSHELL_REQUIRED_ABI} or newer is required, "
                f"got v{abi_version}"
            ),
            baseline_excluded_root=str(root / OPENSHELL_PRIVATE_ROOT),
        )

    private_path = root / OPENSHELL_PRIVATE_ROOT
    try:
        priv_st = os.lstat(private_path)
    except FileNotFoundError:
        priv_st = None
    if priv_st is not None and not stat.S_ISDIR(priv_st.st_mode):
        return ExtractedLandlockProfile(
            abi_version=abi_version,
            compatibility="hard_requirement",
            path_open_mode="current_user",
            handled_access_fs=int(access_all),
            handled_access_flags=access_all.flag_names(),
            rules=[],
            skipped_paths=[
                LandlockSkippedPath(
                    configured_path=str(private_path),
                    mode="baseline",
                    reason="invalid_private_root",
                    fatal=True,
                    detail="private sandbox root must be a real directory",
                )
            ],
            enforced=False,
            fatal_error="private sandbox root must be a real directory",
            baseline_excluded_root=str(private_path),
        )

    rules: list[LandlockRule] = []
    skipped: list[LandlockSkippedPath] = []
    entries = sorted(os.listdir(root))
    for name in entries:
        entry_path = root / name
        if name == OPENSHELL_PRIVATE_ROOT:
            skipped.append(
                LandlockSkippedPath(
                    configured_path=str(entry_path),
                    mode="baseline",
                    reason="excluded_private_root",
                    fatal=False,
                )
            )
            continue
        try:
            st = os.lstat(entry_path)
        except OSError as exc:
            skipped.append(
                LandlockSkippedPath(
                    configured_path=str(entry_path),
                    mode="baseline",
                    reason="inaccessible",
                    fatal=False,
                    detail=str(exc),
                )
            )
            continue
        if stat.S_ISLNK(st.st_mode):
            skipped.append(
                LandlockSkippedPath(
                    configured_path=str(entry_path),
                    mode="baseline",
                    reason="root_symlink_omitted",
                    fatal=False,
                )
            )
            continue
        kind = _classify_stat_mode(st.st_mode)
        allowed = tailor_access_for_target(access_all, kind, abi_version)
        rules.append(
            LandlockRule(
                configured_path=str(entry_path),
                resolved_path=str(entry_path),
                access_mask=int(allowed),
                access_flags=allowed.flag_names(),
                mode="baseline",
                target_kind=kind,
                order=len(rules),
            )
        )

    fatal_error = None
    enforced = True
    if not rules:
        fatal_error = "capability-free Landlock baseline found no usable root entries"
        enforced = False

    return ExtractedLandlockProfile(
        abi_version=abi_version,
        compatibility="hard_requirement",
        path_open_mode="current_user",
        handled_access_fs=int(access_all),
        handled_access_flags=access_all.flag_names(),
        rules=rules,
        skipped_paths=skipped,
        enforced=enforced,
        fatal_error=fatal_error,
        baseline_excluded_root=str(private_path),
    )


def inspect_openshell_landlock_source(
    landlock_rs: Path,
) -> tuple[dict[str, Any], list[SourceProvenance]]:
    """Verify structural invariants against pinned `landlock.rs` and return line provenance."""
    lines = landlock_rs.read_text(encoding="utf-8").splitlines()
    rel = "crates/openshell-sandbox/src/sandbox/linux/landlock.rs"

    def find_line(needle: str) -> int:
        for idx, line in enumerate(lines, start=1):
            if needle in line:
                return idx
        raise AssertionError(
            f"Expected structural anchor {needle!r} not found in {landlock_rs}"
        )

    required_abi_line = find_line("const REQUIRED_ABI: i32 = 3;")
    baseline_line = find_line("fn prepare_capability_free_baseline_at(")
    prepare_line = find_line("fn prepare_with_path_open_mode(")
    abi_v3_line = find_line("let abi = ABI::V3;")
    from_all_line = find_line("let access_all = AccessFs::from_all(abi);")
    from_read_line = find_line("let access_read = AccessFs::from_read(abi);")
    access_fd_line = find_line("fn access_for_path_fd(")
    open_path_line = find_line("fn open_policy_path(")
    unsafe_symlink_line = find_line("return Err(PolicyPathError::UnsafeSymlink);")
    try_open_line = find_line("fn try_open_path(")

    facts: dict[str, Any] = {
        "required_abi": 3,
        "policy_abi": "ABI::V3",
        "private_root": OPENSHELL_PRIVATE_ROOT,
        "uses_access_fs_from_all": True,
        "uses_access_fs_from_read": True,
        "tailors_file_access_with_from_file": "AccessFs::from_file(abi)"
        in "\n".join(lines[access_fd_line - 1 : access_fd_line + 15]),
        "rejects_mutable_ancestor_symlinks": True,
    }
    provenance = [
        SourceProvenance(
            file=rel,
            start_line=required_abi_line,
            end_line=required_abi_line,
            symbol="REQUIRED_ABI",
            note="Mandatory Landlock ABI v3 floor (Linux 6.2+ with TRUNCATE and REFER)",
        ),
        SourceProvenance(
            file=rel,
            start_line=baseline_line,
            end_line=baseline_line + 75,
            symbol="prepare_capability_free_baseline_at",
            note="Root-entry allowlist omitting .openshell and root symlinks",
        ),
        SourceProvenance(
            file=rel,
            start_line=prepare_line,
            end_line=from_read_line + 30,
            symbol="prepare_with_path_open_mode",
            note=f"Compiles ABI::V3 (L{abi_v3_line}) from_all (L{from_all_line}) / from_read (L{from_read_line}) PathBeneath rules",
        ),
        SourceProvenance(
            file=rel,
            start_line=access_fd_line,
            end_line=access_fd_line + 12,
            symbol="access_for_path_fd",
            note="Masks non-directory targets with AccessFs::from_file(abi)",
        ),
        SourceProvenance(
            file=rel,
            start_line=open_path_line,
            end_line=try_open_line + 65,
            symbol="open_policy_path / try_open_path",
            note=f"Rejects mutable-ancestor symlinks (L{unsafe_symlink_line}); skips missing paths in best_effort/current_user",
        ),
    ]
    return facts, provenance
