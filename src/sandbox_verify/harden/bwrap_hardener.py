"""Deterministic preparation of mount plans over a concrete directory snapshot."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field, replace
import os
from pathlib import PurePosixPath
import stat
from typing import Iterable

from sandbox_verify.extractors.ast_types import BwrapMountOp, ParsedBwrapProfile
from sandbox_verify.extractors.bwrap_parser import (
    AUX_ONE_ARG_FLAGS,
    BOOL_FLAG_ATTRS,
    ONE_ARG_MOUNT_OPS,
    TWO_ARG_MOUNT_OPS,
    parse_bwrap_argv,
)

from .diagnostics import (
    HardeningConfig,
    HardeningDiagnostic,
    HardeningResult,
    PathLike,
    ProtectedPath,
    Selector,
    absolute,
    branches,
    covers,
)


_READ_ONLY = {
    "--bind": "--ro-bind", "--bind-try": "--ro-bind",
    "--dev-bind": "--ro-bind", "--dev-bind-try": "--ro-bind",
    "--bind-fd": "--ro-bind-fd", "--bind-data": "--ro-bind-data",
    "--ro-bind-try": "--ro-bind",
}
_ONE_ARG = AUX_ONE_ARG_FLAGS | {
    "--uid", "--gid", "--chdir", "--hostname", "--args", "--unsetenv",
    "--cap-add", "--cap-drop", "--seccomp", "--add-seccomp-fd",
}


def _flag_tokens(profile: ParsedBwrapProfile) -> list[str]:
    flags = profile.flags
    argv = []
    if profile.raw_argv and parse_bwrap_argv(profile.raw_argv).flags == flags:
        # Keep interleaved set/unset, cap changes and seccomp spellings intact.
        raw = profile.raw_argv
        i = int(raw[0] == profile.binary)
        while i < len(raw) and raw[i].startswith("-") and raw[i] != "--":
            flag = raw[i]
            if flag in TWO_ARG_MOUNT_OPS:
                i += 3
            elif flag in ONE_ARG_MOUNT_OPS or flag in ("--perms", "--size"):
                i += 2
            else:
                count = 3 if flag == "--setenv" else 2 if flag in _ONE_ARG else 1
                argv.extend(raw[i:i + count])
                i += count
        return argv
    argv.extend(flag for flag, attr in BOOL_FLAG_ATTRS.items() if getattr(flags, attr))
    for attr in ("chdir", "uid", "gid", "hostname"):
        value = getattr(flags, attr)
        if value is not None:
            argv.extend(["--" + attr, str(value)])
    for key, value in flags.setenv:
        argv.extend(["--setenv", key, value])
    for flag, values in (("--unsetenv", flags.unsetenv), ("--cap-drop", flags.cap_drop),
                         ("--cap-add", flags.cap_add), ("--args", flags.args_fds)):
        for value in values:
            argv.extend([flag, value])
    for i, fd in enumerate(flags.seccomp_fds):
        argv.extend(["--add-seccomp-fd" if i else "--seccomp", fd])
    for flag, values in flags.extra_flags:
        argv.extend([flag, *values])
    return argv


def _mount_tokens(m: BwrapMountOp) -> tuple[str, ...]:
    tokens = []
    if m.perms is not None:
        tokens.extend(["--perms", m.perms])
    if m.size is not None:
        tokens.extend(["--size", str(m.size)])
    tokens.append(m.op)
    if m.src is not None:
        tokens.append(m.src)
    tokens.append(m.dest)
    return tuple(tokens)


def render_bwrap_argv(profile: ParsedBwrapProfile) -> list[str]:
    argv = [profile.binary, *_flag_tokens(profile)]
    for mount in profile.mounts:
        argv.extend(_mount_tokens(mount))
    if profile.command:
        argv.extend(["--", *profile.command])
    return argv


@dataclass
class _Plan:
    targets: set[str] = field(default_factory=set)
    overlays: set[str] = field(default_factory=set)
    refused_parents: set[str] = field(default_factory=set)
    diagnostics: list[HardeningDiagnostic] = field(default_factory=list)

    def missing(self, name: str, origin: str, reason: str, *, allow: bool = False):
        # A synthetic bind from a nonexistent name cannot enforce an obligation.
        # Return an explicit refusal in the plan instead of a runnable placeholder.
        if allow:
            self.refused_parents.add(str(PurePosixPath(name).parent))
        self.diagnostics.append(HardeningDiagnostic(
            "H-BWRAP-3" if allow else "H-BWRAP-4", "error", "N4",
            "Cannot widen a leaf grant." if allow else "Required protection is unresolved.",
            {"path": name, "pattern": origin, "lookup": reason,
             "intent": "allow" if allow else "deny", "action": "reject"},
        ))


def _lookup(path: str, root: str | None = None) -> str:
    try:
        if root:
            if not covers(root, path):
                return "outside_root"
            for parent in reversed(PurePosixPath(path).parents):
                if covers(root, str(parent)) and stat.S_ISLNK(os.lstat(parent).st_mode):
                    return "unresolved_link"
        mode = os.lstat(path).st_mode
    except FileNotFoundError:
        return "missing"
    except PermissionError:
        return "inaccessible"
    except NotADirectoryError:
        return "wrong_kind"
    except OSError:
        return "unavailable"
    if stat.S_ISLNK(mode):
        return "unresolved_link"
    if stat.S_ISDIR(mode):
        return "directory"
    return "file" if stat.S_ISREG(mode) else "wrong_kind"


def _enumerate(root: str, selectors, config: HardeningConfig, plan: _Plan):
    errors = []
    matched = [0] * len(selectors)

    def failed(exc: OSError):
        errors.append(exc.filename or root)

    if _lookup(root) != "directory":
        errors.append(root)
    else:
        for parent, dirs, files in os.walk(root, onerror=failed, followlinks=False):
            dirs.sort()
            # Directory entries are candidates themselves, even without children.
            for name in [parent, *(os.path.join(parent, f) for f in sorted(files))]:
                if name == parent and not dirs and not files and not config.protect_empty_dirs:
                    continue
                for i, selector in enumerate(selectors):
                    if selector.matches(name):
                        matched[i] += 1
                        plan.targets.add(name)
                        if (kind := _lookup(name)) in ("directory", "file"):
                            plan.overlays.add(name)
                        else:
                            plan.missing(name, selector.origin, kind)
            for child in dirs:
                path = os.path.join(parent, child)
                if os.path.islink(path):
                    errors.append(path)

    plan.diagnostics.append(HardeningDiagnostic(
        "H-BWRAP-4", "error" if errors else "info", "N3",
        "Enumerated the requested tree without following directory links.",
        {"root": root, "status": "incomplete" if errors else "complete",
         "unvisited": errors, "matches": matched,
         "patterns": [s.origin for s in selectors]},
    ))
    if not errors:
        for selector, count in zip(selectors, matched):
            if not count:
                plan.missing(selector.path, selector.origin, "no_match")


def _prepare(
    profile: ParsedBwrapProfile,
    paths: Iterable[Selector],
    root: str | None,
    config: HardeningConfig,
    allow_paths: Iterable[PathLike],
    missing_allow_paths: Iterable[PathLike],
    missing_deny_paths: Iterable[PathLike],
    mask_paths: Iterable[PathLike],
    mask_sources: set[str],
) -> _Plan:
    plan = _Plan()
    destinations = {absolute(m.dest) for m in profile.mounts}
    for p in mask_paths:
        name = absolute(p, root)
        plan.targets.add(name)
        if name not in destinations:
            plan.missing(name, os.fspath(p), "missing_mask")
    plan.targets.update(absolute(m.dest) for m in profile.mounts if m.src in mask_sources)
    if profile.flags.args_fds:
        plan.diagnostics.append(HardeningDiagnostic(
            "OPAQUE_ARGS", "error", "N1", "Expand descriptor arguments before preparation."
        ))
    if config.forbid_missing_allow_widening:
        for p in allow_paths:
            path = absolute(p, root)
            kind = _lookup(path, root)
            if kind not in ("file", "directory"):
                plan.missing(path, os.fspath(p), kind, allow=True)
        for p in missing_allow_paths:
            plan.missing(absolute(p, root), os.fspath(p), "missing", allow=True)
    for p in missing_deny_paths:
        name = absolute(p, root)
        plan.targets.add(name)
        plan.missing(name, os.fspath(p), "missing")
    dynamic = []
    for selector in branches(paths, root):
        plan.targets.update(filter(selector.matches, destinations))
        if selector.regex:
            if root is None or not covers(root, selector.path):
                plan.diagnostics.append(HardeningDiagnostic(
                    "H-BWRAP-4", "error", "N3", "Glob needs a containing tree root.",
                    {"status": "unavailable", "pattern": selector.origin},
                ))
            else:
                dynamic.append(selector)
            continue
        name = selector.path
        plan.targets.add(name)
        kind = _lookup(name, root)
        if kind in ("file", "directory"):
            plan.overlays.add(name)
        else:
            plan.missing(name, selector.origin, kind)
    if dynamic:
        _enumerate(root, dynamic, config, plan)
    # Identity overlays are meaningful only below identity-mapped ancestors.
    # Do not re-expose host content inside a substitute directory or tmpfs.
    mappings = {}
    for m in profile.mounts:
        if m.op not in ("--dir", "--chmod", "--remount-ro"):
            name = absolute(m.dest)
            mappings[name] = mappings.get(name, True) and m.src == m.dest
    for path in sorted(plan.overlays - mappings.keys()):
        nearest = next((str(p) for p in PurePosixPath(path).parents if str(p) in mappings), None)
        if nearest and not mappings[nearest]:
            plan.overlays.remove(path)
            plan.diagnostics.append(HardeningDiagnostic(
                "H-BWRAP-4", "error", "N6", "Cannot assume an identity-mapped source.",
                {"path": path, "ancestor": nearest, "action": "reject"},
            ))
    return plan


def _lower(
    profile: ParsedBwrapProfile,
    plan: _Plan,
    config: HardeningConfig,
    mask_sources: set[str],
    root: str | None = None,
) -> tuple[ParsedBwrapProfile, list[HardeningDiagnostic], list[str]]:
    mounts = []
    diagnostics = []
    applied = []
    remounts = {absolute(m.dest) for m in profile.mounts if m.op == "--remount-ro"}
    last_readonly = {absolute(m.dest): i for i, m in enumerate(profile.mounts)
                     if m.is_readonly and m.op != "--remount-ro"}
    for index, m in enumerate(profile.mounts):
        name = absolute(m.dest)
        parents = [str(p) for p in PurePosixPath(name).parents]
        protected = name in plan.targets or not plan.targets.isdisjoint(parents)
        # Never revive a writable exception previously hidden by a later
        # read-only parent when moving parent mounts before descendants.
        shadowed = not m.is_readonly and any(last_readonly.get(p, -1) > index for p in parents)
        refused = name in plan.refused_parents
        if refused or shadowed or (config.enforce_ro_masks and protected):
            code = "H-BWRAP-3" if refused else "H-BWRAP-2"
            if m.op in _READ_ONLY:
                m = replace(m, op=_READ_ONLY[m.op])
                diagnostics.append(HardeningDiagnostic(
                    code, "warning", "N4" if refused else "N6",
                    "Restricted an existing mount to read-only access.",
                    {"source": m.src, "destination": name, "shadowed": shadowed},
                ))
                if code not in applied:
                    applied.append(code)
            elif m.op == "--tmpfs" and name not in remounts:
                mounts.append(BwrapMountOp("--remount-ro", name))
                remounts.add(name)
                diagnostics.append(HardeningDiagnostic(
                    code, "info", "N6", "Sealed a temporary mount.", {"destination": name},
                ))
                if code not in applied:
                    applied.append(code)
            elif not m.is_readonly and m.op not in ("--dir", "--chmod", "--tmpfs"):
                diagnostics.append(HardeningDiagnostic(
                    code, "error", "N6", "Cannot make this operation read-only.",
                    {"operation": m.op, "destination": name},
                ))
        mounts.append(m)
    existing = {absolute(m.dest) for m in mounts if m.is_readonly or m.op in _READ_ONLY}
    for path in sorted(plan.overlays - existing):
        mounts.append(BwrapMountOp("--ro-bind", path, src=path))
        if "H-BWRAP-4" not in applied:
            applied.append("H-BWRAP-4")

    if config.pin_protected_ancestors:
        # H-BWRAP-6: Pin proper ancestor directories between a surviving writable
        # mount root and each protected read-only overlay via identity `--bind`
        # mountpoints so Linux VFS rejects parent-directory swap with EBUSY
        # (discharging Remark 7.20's ancestor-pinning obligation M3).
        _WRITABLE_ID_OPS = ("--bind", "--bind-try", "--dev-bind", "--dev-bind-try")
        mount_by_dest: dict[str, BwrapMountOp] = {}
        for m in mounts:
            if m.op != "--remount-ro":
                mount_by_dest[absolute(m.dest)] = m
        ro_dests = {
            absolute(m.dest)
            for m in mounts
            if m.is_readonly or absolute(m.dest) in remounts
        }
        protected_overlays = sorted(
            d for d in (plan.targets | plan.overlays) if d in ro_dests
        )
        for dest in protected_overlays:
            for anc_path in reversed(PurePosixPath(dest).parents):
                anc = str(anc_path)
                if anc == "/" or anc in mount_by_dest or anc in plan.targets or anc in plan.refused_parents:
                    continue
                covering = [
                    p for p in mount_by_dest if p != anc and covers(p, anc)
                ]
                if not covering:
                    continue
                nearest = max(covering, key=lambda p: (len(PurePosixPath(p).parts), len(p)))
                nearest_m = mount_by_dest[nearest]
                if (
                    nearest_m.op in _WRITABLE_ID_OPS
                    and nearest not in remounts
                    and nearest_m.src is not None
                    and absolute(nearest_m.src) == nearest
                ):
                    if root is not None and _lookup(anc, root) != "directory":
                        continue
                    pin = BwrapMountOp("--bind", anc, src=anc)
                    mounts.append(pin)
                    mount_by_dest[anc] = pin
                    diagnostics.append(HardeningDiagnostic(
                        "H-BWRAP-6", "info", "N5",
                        "Pinned protected ancestor directory as an identity mountpoint to block parent-directory swap.",
                        {"ancestor": anc, "target": dest, "writable_root": nearest},
                    ))
                    if "H-BWRAP-6" not in applied:
                        applied.append("H-BWRAP-6")

    def priority(m):
        # Remounts follow the setup operations (including --dir) they seal.
        depth = len(PurePosixPath(m.dest).parts)
        if m.op == "--remount-ro":
            return (1, -depth, 0)
        mask = (m.src in mask_sources or m.op == "--ro-bind-data"
                or (m.op == "--tmpfs" and absolute(m.dest) in remounts))
        return (0, depth, 3 if mask else 2 if m.is_readonly else 1 if m.op == "--tmpfs" else 0)

    ordered = sorted(mounts, key=priority)
    if ordered != mounts:
        applied.append("H-BWRAP-1")
        diagnostics.append(HardeningDiagnostic(
            "H-BWRAP-1", "info", "N5", "Scheduled parents before overlays and final remounts."
        ))
    ordered = [replace(m, order=i) for i, m in enumerate(ordered)]
    return replace(profile, mounts=ordered), diagnostics, applied


def harden_bwrap(
    profile: ParsedBwrapProfile,
    protected_paths: Iterable[Selector] = (),
    *,
    tree_root: PathLike | None = None,
    protected_patterns: Iterable[PathLike] = (),
    mask_paths: Iterable[PathLike] = (),
    mask_sources: Iterable[PathLike] = (),
    allow_paths: Iterable[PathLike] = (),
    missing_allow_paths: Iterable[PathLike] = (),
    missing_deny_paths: Iterable[PathLike] = (),
    config: HardeningConfig = HardeningConfig(),
) -> HardeningResult:
    """Prepare a plan for an identity-mapped tree. Reject unresolved obligations.

    Relative declarations use tree_root. Supply mask_paths for destination names
    and mask_sources for substitute files. The proof checks the same snapshot
    twice, without rescanning a potentially changing filesystem.
    """
    root = absolute(tree_root) if tree_root is not None else None
    paths = (*protected_paths, *(ProtectedPath(p, "glob") for p in protected_patterns))
    sources = {"/dev/null", *(absolute(p, root) for p in mask_sources)}
    plan = _prepare(profile, paths, root, config, allow_paths, missing_allow_paths,
                    missing_deny_paths, mask_paths, sources)
    lowered, diagnostics, applied = _lower(profile, plan, config, sources, root=root)
    argv = render_bwrap_argv(lowered)
    parsed = parse_bwrap_argv(argv)
    if replace(parsed, raw_argv=[]) != replace(lowered, raw_argv=[]):
        raise ValueError("Mount plan failed argv round trip")

    def writes(p):
        return Counter(_mount_tokens(m) for m in p.mounts if not m.is_readonly)

    added_writes = writes(parsed) - writes(profile)
    if added_writes:
        # H-BWRAP-6 may only add identity `--bind anc anc` mountpoint pins strictly
        # beneath an existing identity writable mount (permission-shrinking: EBUSY).
        _WRITABLE_ID_OPS = ("--bind", "--bind-try", "--dev-bind", "--dev-bind-try")
        orig_by_dest = {
            absolute(m.dest): m for m in profile.mounts if m.op != "--remount-ro"
        }
        orig_remounts = {absolute(m.dest) for m in profile.mounts if m.op == "--remount-ro"}
        for tokens in added_writes:
            if not (
                config.pin_protected_ancestors
                and len(tokens) == 3
                and tokens[0] == "--bind"
                and tokens[1] == tokens[2]
            ):
                raise ValueError("Normalization introduced a writable mount")
            anc = absolute(tokens[2])
            covering = [p for p in orig_by_dest if p != anc and covers(p, anc)]
            if not covering:
                raise ValueError("Normalization introduced a writable mount")
            nearest = max(covering, key=lambda p: (len(PurePosixPath(p).parts), len(p)))
            nm = orig_by_dest[nearest]
            if not (
                nm.op in _WRITABLE_ID_OPS
                and nearest not in orig_remounts
                and nm.src is not None
                and absolute(nm.src) == nearest
                and any(covers(anc, t) and anc != t for t in (plan.targets | plan.overlays))
            ):
                raise ValueError("Normalization introduced a writable mount")
    repeated, _, _ = _lower(parsed, plan, config, sources, root=root)
    if render_bwrap_argv(repeated) != argv:
        raise ValueError("Mount normalization did not reach a fixed point")
    return HardeningResult("bwrap", parsed, argv, plan.diagnostics + diagnostics,
                           [*applied, "H-BWRAP-5"], True)
