"""Self-contained JSON-serializable AST types for OS sandbox policy extractors.

Defines structured representations for:
- macOS Seatbelt SBPL profiles (`ParsedSBPLProfile`, `SBPLRule`, `SBPLFilter`, `SBPLModifier`)
- Linux Bubblewrap invocations (`ParsedBwrapProfile`, `BwrapMountOp`, `BwrapFlags`)
- Linux Landlock rulesets (`ExtractedLandlockProfile`, `LandlockRule`, `LandlockSkippedPath`, `AccessFs`)
- Unified extraction results with pinned target provenance (`TargetExtractionResult`, `SourceProvenance`)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import IntFlag
import json
from typing import Any


# ---------------------------------------------------------------------------
# Source Provenance
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SourceProvenance:
    """Reference to an exact file/line span in a pinned upstream compiler."""

    file: str
    start_line: int | None = None
    end_line: int | None = None
    symbol: str | None = None
    note: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "start_line": self.start_line,
            "end_line": self.end_line,
            "symbol": self.symbol,
            "note": self.note,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SourceProvenance:
        return cls(
            file=str(data["file"]),
            start_line=data.get("start_line"),
            end_line=data.get("end_line"),
            symbol=data.get("symbol"),
            note=data.get("note"),
        )


# ---------------------------------------------------------------------------
# macOS Seatbelt SBPL AST
# ---------------------------------------------------------------------------


@dataclass
class SBPLFilter:
    """A filter predicate or boolean combinator inside an SBPL rule."""

    kind: str
    value: str | None = None
    values: list[str] = field(default_factory=list)
    is_regex_literal: bool = False
    param_name: str | None = None
    children: list[SBPLFilter] = field(default_factory=list)
    raw: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "value": self.value,
            "values": list(self.values),
            "is_regex_literal": self.is_regex_literal,
            "param_name": self.param_name,
            "children": [c.to_dict() for c in self.children],
            "raw": self.raw,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SBPLFilter:
        return cls(
            kind=str(data["kind"]),
            value=data.get("value"),
            values=[str(v) for v in data.get("values", [])],
            is_regex_literal=bool(data.get("is_regex_literal", False)),
            param_name=data.get("param_name"),
            children=[cls.from_dict(c) for c in data.get("children", [])],
            raw=data.get("raw"),
        )

    def iter_descendants(self) -> list[SBPLFilter]:
        """Return self and all nested child filters in pre-order."""
        out: list[SBPLFilter] = [self]
        for child in self.children:
            out.extend(child.iter_descendants())
        return out


@dataclass
class SBPLModifier:
    """A `(with ...)` rule modifier such as `(with message "...")` or `(with no-report)`."""

    kind: str
    value: str | None = None
    raw: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "value": self.value,
            "raw": self.raw,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SBPLModifier:
        return cls(
            kind=str(data["kind"]),
            value=data.get("value"),
            raw=data.get("raw"),
        )


@dataclass
class SBPLRule:
    """A single top-level `(allow ...)` or `(deny ...)` rule in an SBPL profile."""

    action: str  # "allow" or "deny"
    operations: list[str]
    filters: list[SBPLFilter] = field(default_factory=list)
    modifiers: list[SBPLModifier] = field(default_factory=list)
    condition: str | None = None
    order: int = 0
    line: int | None = None
    raw: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "action": self.action,
            "operations": list(self.operations),
            "filters": [f.to_dict() for f in self.filters],
            "modifiers": [m.to_dict() for m in self.modifiers],
            "condition": self.condition,
            "order": self.order,
            "line": self.line,
            "raw": self.raw,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SBPLRule:
        return cls(
            action=str(data["action"]),
            operations=[str(op) for op in data.get("operations", [])],
            filters=[SBPLFilter.from_dict(f) for f in data.get("filters", [])],
            modifiers=[SBPLModifier.from_dict(m) for m in data.get("modifiers", [])],
            condition=data.get("condition"),
            order=int(data.get("order", 0)),
            line=data.get("line"),
            raw=data.get("raw"),
        )

    def all_filters(self) -> list[SBPLFilter]:
        """Return all filters and nested sub-filters in this rule."""
        out: list[SBPLFilter] = []
        for f in self.filters:
            out.extend(f.iter_descendants())
        return out


@dataclass
class ParsedSBPLProfile:
    """Complete parsed AST of a macOS Seatbelt SBPL profile."""

    version: int | None = None
    imports: list[str] = field(default_factory=list)
    default_action: str | None = None
    params: dict[str, str] = field(default_factory=dict)
    rules: list[SBPLRule] = field(default_factory=list)
    extra_forms: list[str] = field(default_factory=list)
    raw_profile: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "version": self.version,
            "imports": list(self.imports),
            "default_action": self.default_action,
            "params": dict(self.params),
            "rules": [r.to_dict() for r in self.rules],
            "extra_forms": list(self.extra_forms),
            "raw_profile": self.raw_profile,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ParsedSBPLProfile:
        return cls(
            version=data.get("version"),
            imports=[str(i) for i in data.get("imports", [])],
            default_action=data.get("default_action"),
            params={str(k): str(v) for k, v in data.get("params", {}).items()},
            rules=[SBPLRule.from_dict(r) for r in data.get("rules", [])],
            extra_forms=[str(e) for e in data.get("extra_forms", [])],
            raw_profile=str(data.get("raw_profile", "")),
        )

    def rules_for_operation(
        self, operation: str, *, action: str | None = None
    ) -> list[SBPLRule]:
        """Return rules mentioning `operation` (exact match), optionally filtered by action."""
        return [
            r
            for r in self.rules
            if operation in r.operations and (action is None or r.action == action)
        ]

    def has_fcntl_deny(self, commands: set[int] | list[int] | tuple[int, ...]) -> bool:
        """Check whether the profile explicitly denies `system-fcntl` for all given command numbers."""
        needed = {str(c) for c in commands}
        denied: set[str] = set()
        for rule in self.rules:
            if rule.action == "deny" and "system-fcntl" in rule.operations:
                for flt in rule.all_filters():
                    if flt.kind == "fcntl-command":
                        if flt.values:
                            denied.update(flt.values)
                        elif flt.value is not None:
                            denied.add(flt.value)
        return needed.issubset(denied)


# ---------------------------------------------------------------------------
# Linux Bubblewrap AST
# ---------------------------------------------------------------------------


READONLY_BWRAP_OPS: frozenset[str] = frozenset(
    {
        "--ro-bind",
        "--ro-bind-try",
        "--ro-bind-fd",
        "--ro-bind-data",
        "--remount-ro",
    }
)


@dataclass
class BwrapMountOp:
    """A single ordered filesystem/mount operation in a `bwrap` argv."""

    op: str
    dest: str
    src: str | None = None
    perms: str | None = None
    size: int | None = None
    order: int = 0

    @property
    def is_readonly(self) -> bool:
        return self.op in READONLY_BWRAP_OPS

    @property
    def is_try(self) -> bool:
        return self.op.endswith("-try")

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": self.op,
            "dest": self.dest,
            "src": self.src,
            "perms": self.perms,
            "size": self.size,
            "order": self.order,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BwrapMountOp:
        return cls(
            op=str(data["op"]),
            dest=str(data["dest"]),
            src=data.get("src"),
            perms=data.get("perms"),
            size=data.get("size"),
            order=int(data.get("order", 0)),
        )


@dataclass
class BwrapFlags:
    """Namespace, lifecycle, capability, seccomp, and environment flags for `bwrap`."""

    unshare_all: bool = False
    unshare_user: bool = False
    unshare_user_try: bool = False
    unshare_ipc: bool = False
    unshare_pid: bool = False
    unshare_net: bool = False
    unshare_uts: bool = False
    unshare_cgroup: bool = False
    unshare_cgroup_try: bool = False
    share_net: bool = False
    die_with_parent: bool = False
    new_session: bool = False
    disable_userns: bool = False
    as_pid_1: bool = False
    clearenv: bool = False
    chdir: str | None = None
    uid: int | None = None
    gid: int | None = None
    hostname: str | None = None
    seccomp_fds: list[str] = field(default_factory=list)
    cap_drop: list[str] = field(default_factory=list)
    cap_add: list[str] = field(default_factory=list)
    setenv: list[tuple[str, str]] = field(default_factory=list)
    unsetenv: list[str] = field(default_factory=list)
    args_fds: list[str] = field(default_factory=list)
    extra_flags: list[tuple[str, list[str]]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "unshare_all": self.unshare_all,
            "unshare_user": self.unshare_user,
            "unshare_user_try": self.unshare_user_try,
            "unshare_ipc": self.unshare_ipc,
            "unshare_pid": self.unshare_pid,
            "unshare_net": self.unshare_net,
            "unshare_uts": self.unshare_uts,
            "unshare_cgroup": self.unshare_cgroup,
            "unshare_cgroup_try": self.unshare_cgroup_try,
            "share_net": self.share_net,
            "die_with_parent": self.die_with_parent,
            "new_session": self.new_session,
            "disable_userns": self.disable_userns,
            "as_pid_1": self.as_pid_1,
            "clearenv": self.clearenv,
            "chdir": self.chdir,
            "uid": self.uid,
            "gid": self.gid,
            "hostname": self.hostname,
            "seccomp_fds": list(self.seccomp_fds),
            "cap_drop": list(self.cap_drop),
            "cap_add": list(self.cap_add),
            "setenv": [[k, v] for k, v in self.setenv],
            "unsetenv": list(self.unsetenv),
            "args_fds": list(self.args_fds),
            "extra_flags": [[flag, list(vals)] for flag, vals in self.extra_flags],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BwrapFlags:
        return cls(
            unshare_all=bool(data.get("unshare_all", False)),
            unshare_user=bool(data.get("unshare_user", False)),
            unshare_user_try=bool(data.get("unshare_user_try", False)),
            unshare_ipc=bool(data.get("unshare_ipc", False)),
            unshare_pid=bool(data.get("unshare_pid", False)),
            unshare_net=bool(data.get("unshare_net", False)),
            unshare_uts=bool(data.get("unshare_uts", False)),
            unshare_cgroup=bool(data.get("unshare_cgroup", False)),
            unshare_cgroup_try=bool(data.get("unshare_cgroup_try", False)),
            share_net=bool(data.get("share_net", False)),
            die_with_parent=bool(data.get("die_with_parent", False)),
            new_session=bool(data.get("new_session", False)),
            disable_userns=bool(data.get("disable_userns", False)),
            as_pid_1=bool(data.get("as_pid_1", False)),
            clearenv=bool(data.get("clearenv", False)),
            chdir=data.get("chdir"),
            uid=data.get("uid"),
            gid=data.get("gid"),
            hostname=data.get("hostname"),
            seccomp_fds=[str(s) for s in data.get("seccomp_fds", [])],
            cap_drop=[str(c) for c in data.get("cap_drop", [])],
            cap_add=[str(c) for c in data.get("cap_add", [])],
            setenv=[(str(pair[0]), str(pair[1])) for pair in data.get("setenv", [])],
            unsetenv=[str(u) for u in data.get("unsetenv", [])],
            args_fds=[str(a) for a in data.get("args_fds", [])],
            extra_flags=[
                (str(item[0]), [str(x) for x in item[1]])
                for item in data.get("extra_flags", [])
            ],
        )


@dataclass
class ParsedBwrapProfile:
    """Complete parsed AST of a `bwrap` command-line invocation."""

    binary: str = "bwrap"
    mounts: list[BwrapMountOp] = field(default_factory=list)
    flags: BwrapFlags = field(default_factory=BwrapFlags)
    command: list[str] = field(default_factory=list)
    raw_argv: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "binary": self.binary,
            "mounts": [m.to_dict() for m in self.mounts],
            "flags": self.flags.to_dict(),
            "command": list(self.command),
            "raw_argv": list(self.raw_argv),
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ParsedBwrapProfile:
        return cls(
            binary=str(data.get("binary", "bwrap")),
            mounts=[BwrapMountOp.from_dict(m) for m in data.get("mounts", [])],
            flags=BwrapFlags.from_dict(data.get("flags", {})),
            command=[str(c) for c in data.get("command", [])],
            raw_argv=[str(a) for a in data.get("raw_argv", [])],
        )

    def mounts_for_dest(self, dest: str) -> list[BwrapMountOp]:
        """Return all mount operations targeting `dest`, in exact mount order."""
        return [m for m in self.mounts if m.dest == dest]


# ---------------------------------------------------------------------------
# Linux Landlock AST
# ---------------------------------------------------------------------------


class AccessFs(IntFlag):
    """Linux kernel `LANDLOCK_ACCESS_FS_*` bitflags (ABI v1 through v5)."""

    NONE = 0
    EXECUTE = 1 << 0       # 0x0001 (ABI v1)
    WRITE_FILE = 1 << 1    # 0x0002 (ABI v1)
    READ_FILE = 1 << 2     # 0x0004 (ABI v1)
    READ_DIR = 1 << 3      # 0x0008 (ABI v1, dir only)
    REMOVE_DIR = 1 << 4    # 0x0010 (ABI v1, dir only)
    REMOVE_FILE = 1 << 5   # 0x0020 (ABI v1, dir only)
    MAKE_CHAR = 1 << 6     # 0x0040 (ABI v1, dir only)
    MAKE_DIR = 1 << 7      # 0x0080 (ABI v1, dir only)
    MAKE_REG = 1 << 8      # 0x0100 (ABI v1, dir only)
    MAKE_SOCK = 1 << 9     # 0x0200 (ABI v1, dir only)
    MAKE_FIFO = 1 << 10    # 0x0400 (ABI v1, dir only)
    MAKE_BLOCK = 1 << 11   # 0x0800 (ABI v1, dir only)
    MAKE_SYM = 1 << 12     # 0x1000 (ABI v1, dir only)
    REFER = 1 << 13        # 0x2000 (ABI v2, Linux 5.19, dir only)
    TRUNCATE = 1 << 14     # 0x4000 (ABI v3, Linux 6.2)
    IOCTL_DEV = 1 << 15    # 0x8000 (ABI v5, Linux 6.10)

    @classmethod
    def from_all(cls, abi: int) -> AccessFs:
        """Mirror `landlock::AccessFs::from_all(abi)` from rust-landlock 0.4."""
        if abi < 1:
            raise ValueError(f"Unsupported Landlock ABI version: {abi}")
        mask = (
            cls.EXECUTE
            | cls.WRITE_FILE
            | cls.READ_FILE
            | cls.READ_DIR
            | cls.REMOVE_DIR
            | cls.REMOVE_FILE
            | cls.MAKE_CHAR
            | cls.MAKE_DIR
            | cls.MAKE_REG
            | cls.MAKE_SOCK
            | cls.MAKE_FIFO
            | cls.MAKE_BLOCK
            | cls.MAKE_SYM
        )
        if abi >= 2:
            mask |= cls.REFER
        if abi >= 3:
            mask |= cls.TRUNCATE
        if abi >= 5:
            mask |= cls.IOCTL_DEV
        return mask

    @classmethod
    def from_read(cls, abi: int) -> AccessFs:
        """Mirror `landlock::AccessFs::from_read(abi)` from rust-landlock 0.4."""
        if abi < 1:
            raise ValueError(f"Unsupported Landlock ABI version: {abi}")
        return cls.EXECUTE | cls.READ_FILE | cls.READ_DIR

    @classmethod
    def from_write(cls, abi: int) -> AccessFs:
        """Mirror `landlock::AccessFs::from_write(abi)` from rust-landlock 0.4."""
        if abi < 1:
            raise ValueError(f"Unsupported Landlock ABI version: {abi}")
        mask = (
            cls.WRITE_FILE
            | cls.REMOVE_DIR
            | cls.REMOVE_FILE
            | cls.MAKE_CHAR
            | cls.MAKE_DIR
            | cls.MAKE_REG
            | cls.MAKE_SOCK
            | cls.MAKE_FIFO
            | cls.MAKE_BLOCK
            | cls.MAKE_SYM
        )
        if abi >= 2:
            mask |= cls.REFER
        if abi >= 3:
            mask |= cls.TRUNCATE
        if abi >= 5:
            mask |= cls.IOCTL_DEV
        return mask

    @classmethod
    def from_file(cls, abi: int) -> AccessFs:
        """Mirror `landlock::AccessFs::from_file(abi)` (non-directory rights)."""
        if abi < 1:
            raise ValueError(f"Unsupported Landlock ABI version: {abi}")
        mask = cls.EXECUTE | cls.WRITE_FILE | cls.READ_FILE
        if abi >= 3:
            mask |= cls.TRUNCATE
        if abi >= 5:
            mask |= cls.IOCTL_DEV
        return mask

    def flag_names(self) -> list[str]:
        """Return canonical ordered list of individual flag names set in this mask."""
        names: list[str] = []
        for member in AccessFs:
            if member is AccessFs.NONE:
                continue
            if (self & member) == member and member.name is not None:
                names.append(member.name)
        return names

    @classmethod
    def from_names(cls, names: list[str]) -> AccessFs:
        mask = cls.NONE
        for name in names:
            mask |= cls[name]
        return mask


@dataclass
class LandlockRule:
    """A compiled Landlock `PathBeneath` rule tied to an opened filesystem object."""

    configured_path: str
    resolved_path: str
    access_mask: int
    access_flags: list[str]
    mode: str  # "read_only" | "read_write" | "baseline"
    target_kind: str = "directory"  # "directory" | "file" | "device" | "other"
    rule_type: str = "PathBeneath"
    followed_symlinks: list[str] = field(default_factory=list)
    order: int = 0

    @property
    def access(self) -> AccessFs:
        return AccessFs(self.access_mask)

    def to_dict(self) -> dict[str, Any]:
        return {
            "rule_type": self.rule_type,
            "configured_path": self.configured_path,
            "resolved_path": self.resolved_path,
            "access_mask": self.access_mask,
            "access_flags": list(self.access_flags),
            "mode": self.mode,
            "target_kind": self.target_kind,
            "followed_symlinks": list(self.followed_symlinks),
            "order": self.order,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LandlockRule:
        return cls(
            rule_type=str(data.get("rule_type", "PathBeneath")),
            configured_path=str(data["configured_path"]),
            resolved_path=str(data["resolved_path"]),
            access_mask=int(data["access_mask"]),
            access_flags=[str(f) for f in data.get("access_flags", [])],
            mode=str(data["mode"]),
            target_kind=str(data.get("target_kind", "directory")),
            followed_symlinks=[str(s) for s in data.get("followed_symlinks", [])],
            order=int(data.get("order", 0)),
        )


@dataclass
class LandlockSkippedPath:
    """Record of a configured policy path skipped or rejected during Landlock compilation."""

    configured_path: str
    mode: str  # "read_only" | "read_write"
    reason: str
    fatal: bool = False
    detail: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "configured_path": self.configured_path,
            "mode": self.mode,
            "reason": self.reason,
            "fatal": self.fatal,
            "detail": self.detail,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LandlockSkippedPath:
        return cls(
            configured_path=str(data["configured_path"]),
            mode=str(data["mode"]),
            reason=str(data["reason"]),
            fatal=bool(data.get("fatal", False)),
            detail=data.get("detail"),
        )


@dataclass
class ExtractedLandlockProfile:
    """Complete extracted AST of a Linux Landlock ruleset compilation."""

    abi_version: int
    compatibility: str  # "best_effort" | "hard_requirement"
    path_open_mode: str = "privileged"  # "privileged" | "current_user"
    handled_access_fs: int = 0
    handled_access_flags: list[str] = field(default_factory=list)
    rules: list[LandlockRule] = field(default_factory=list)
    skipped_paths: list[LandlockSkippedPath] = field(default_factory=list)
    enforced: bool = True
    fatal_error: str | None = None
    include_workdir: bool = False
    workdir: str | None = None
    baseline_excluded_root: str | None = None

    @property
    def handled_access(self) -> AccessFs:
        return AccessFs(self.handled_access_fs)

    def to_dict(self) -> dict[str, Any]:
        return {
            "abi_version": self.abi_version,
            "compatibility": self.compatibility,
            "path_open_mode": self.path_open_mode,
            "handled_access_fs": self.handled_access_fs,
            "handled_access_flags": list(self.handled_access_flags),
            "rules": [r.to_dict() for r in self.rules],
            "skipped_paths": [s.to_dict() for s in self.skipped_paths],
            "enforced": self.enforced,
            "fatal_error": self.fatal_error,
            "include_workdir": self.include_workdir,
            "workdir": self.workdir,
            "baseline_excluded_root": self.baseline_excluded_root,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> ExtractedLandlockProfile:
        return cls(
            abi_version=int(data["abi_version"]),
            compatibility=str(data["compatibility"]),
            path_open_mode=str(data.get("path_open_mode", "privileged")),
            handled_access_fs=int(data.get("handled_access_fs", 0)),
            handled_access_flags=[str(f) for f in data.get("handled_access_flags", [])],
            rules=[LandlockRule.from_dict(r) for r in data.get("rules", [])],
            skipped_paths=[
                LandlockSkippedPath.from_dict(s) for s in data.get("skipped_paths", [])
            ],
            enforced=bool(data.get("enforced", True)),
            fatal_error=data.get("fatal_error"),
            include_workdir=bool(data.get("include_workdir", False)),
            workdir=data.get("workdir"),
            baseline_excluded_root=data.get("baseline_excluded_root"),
        )


# ---------------------------------------------------------------------------
# Unified Extraction Result
# ---------------------------------------------------------------------------


@dataclass
class TargetExtractionResult:
    """Top-level result returned by every target policy extractor."""

    target: str
    commit_sha: str
    backend: str  # "sbpl" | "bwrap" | "landlock"
    extraction_method: str
    raw_artifact: str | list[str]
    sbpl: ParsedSBPLProfile | None = None
    bwrap: ParsedBwrapProfile | None = None
    landlock: ExtractedLandlockProfile | None = None
    provenance: list[SourceProvenance] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "commit_sha": self.commit_sha,
            "backend": self.backend,
            "extraction_method": self.extraction_method,
            "raw_artifact": (
                list(self.raw_artifact)
                if isinstance(self.raw_artifact, list)
                else self.raw_artifact
            ),
            "sbpl": self.sbpl.to_dict() if self.sbpl is not None else None,
            "bwrap": self.bwrap.to_dict() if self.bwrap is not None else None,
            "landlock": self.landlock.to_dict() if self.landlock is not None else None,
            "provenance": [p.to_dict() for p in self.provenance],
            "metadata": dict(self.metadata),
        }

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=False)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> TargetExtractionResult:
        raw_artifact = data["raw_artifact"]
        if isinstance(raw_artifact, list):
            raw_artifact = [str(x) for x in raw_artifact]
        else:
            raw_artifact = str(raw_artifact)
        return cls(
            target=str(data["target"]),
            commit_sha=str(data["commit_sha"]),
            backend=str(data["backend"]),
            extraction_method=str(data["extraction_method"]),
            raw_artifact=raw_artifact,
            sbpl=(
                ParsedSBPLProfile.from_dict(data["sbpl"])
                if data.get("sbpl") is not None
                else None
            ),
            bwrap=(
                ParsedBwrapProfile.from_dict(data["bwrap"])
                if data.get("bwrap") is not None
                else None
            ),
            landlock=(
                ExtractedLandlockProfile.from_dict(data["landlock"])
                if data.get("landlock") is not None
                else None
            ),
            provenance=[
                SourceProvenance.from_dict(p) for p in data.get("provenance", [])
            ],
            metadata=dict(data.get("metadata", {})),
        )

    @classmethod
    def from_json(cls, payload: str) -> TargetExtractionResult:
        return cls.from_dict(json.loads(payload))
