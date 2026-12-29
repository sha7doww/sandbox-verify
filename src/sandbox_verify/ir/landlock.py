"""Static evaluation of one Linux Landlock layer on the setup-time tree.

Each installed ``LANDLOCK_RULE_PATH_BENEATH`` rule binds to a setup inode.
An absent target contributes no bits. Grants accumulate monotonically by
bitwise OR over the object and every covering ancestor, including repeated
rules at the same path. Creation checks use the parent directory. The
mutable verifier follows current parent edges after a move.

The raw union records all grants. Decisions restrict only handled rights.
Handled ``REFER`` requires a grant on both parents and forbids any gain in
handled rights across directories. For unhandled ``REFER``, ``"exdev"`` models
the refusal used by both verifiers for a prepared layer. The standalone
``"unrestricted"`` mode also represents profiles with no layer applied.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

from .policy import is_under, normalize_path, path_depth

__all__ = [
    "LandlockAccess",
    "ACCESS_NAMES",
    "access_mask_names",
    "LandlockRule",
    "LandlockProfile",
]


class LandlockAccess:
    """``LANDLOCK_ACCESS_FS_*`` bit values (uapi/linux/landlock.h)."""

    EXECUTE = 1 << 0
    WRITE_FILE = 1 << 1
    READ_FILE = 1 << 2
    READ_DIR = 1 << 3
    REMOVE_DIR = 1 << 4
    REMOVE_FILE = 1 << 5
    MAKE_CHAR = 1 << 6
    MAKE_DIR = 1 << 7
    MAKE_REG = 1 << 8
    MAKE_SOCK = 1 << 9
    MAKE_FIFO = 1 << 10
    MAKE_BLOCK = 1 << 11
    MAKE_SYM = 1 << 12
    REFER = 1 << 13
    TRUNCATE = 1 << 14
    IOCTL_DEV = 1 << 15


ACCESS_NAMES: dict[int, str] = {
    LandlockAccess.EXECUTE: "EXECUTE",
    LandlockAccess.WRITE_FILE: "WRITE_FILE",
    LandlockAccess.READ_FILE: "READ_FILE",
    LandlockAccess.READ_DIR: "READ_DIR",
    LandlockAccess.REMOVE_DIR: "REMOVE_DIR",
    LandlockAccess.REMOVE_FILE: "REMOVE_FILE",
    LandlockAccess.MAKE_CHAR: "MAKE_CHAR",
    LandlockAccess.MAKE_DIR: "MAKE_DIR",
    LandlockAccess.MAKE_REG: "MAKE_REG",
    LandlockAccess.MAKE_SOCK: "MAKE_SOCK",
    LandlockAccess.MAKE_FIFO: "MAKE_FIFO",
    LandlockAccess.MAKE_BLOCK: "MAKE_BLOCK",
    LandlockAccess.MAKE_SYM: "MAKE_SYM",
    LandlockAccess.REFER: "REFER",
    LandlockAccess.TRUNCATE: "TRUNCATE",
    LandlockAccess.IOCTL_DEV: "IOCTL_DEV",
}

#: Read-only directory + file rights.
RO_MASK = LandlockAccess.READ_FILE | LandlockAccess.READ_DIR | LandlockAccess.EXECUTE
#: Full read/write rights over a directory hierarchy (no REFER).
RW_MASK = (
    RO_MASK
    | LandlockAccess.WRITE_FILE
    | LandlockAccess.MAKE_REG
    | LandlockAccess.MAKE_DIR
    | LandlockAccess.REMOVE_FILE
    | LandlockAccess.REMOVE_DIR
    | LandlockAccess.TRUNCATE
)
#: The ABI-5 superset a compiler would normally put in ``handled_access_fs``.
ALL_HANDLED = RW_MASK | LandlockAccess.REFER | LandlockAccess.MAKE_SYM


def access_mask_names(mask: int) -> tuple[str, ...]:
    return tuple(name for bit, name in sorted(ACCESS_NAMES.items()) if mask & bit)


@dataclass(frozen=True)
class LandlockRule:
    """One ``LANDLOCK_RULE_PATH_BENEATH`` entry.

    ``exists_at_setup=False`` means the compiler could not ``open()`` the path
    when building the ruleset, so no inode could be bound and the rule is not
    installed.
    """

    path: str
    access_mask: int
    exists_at_setup: bool = True
    origin: str = ""

    @property
    def installed(self) -> bool:
        return self.exists_at_setup

    def to_dict(self) -> dict:
        return {
            "path": self.path,
            "access_mask": self.access_mask,
            "access_names": list(access_mask_names(self.access_mask)),
            "exists_at_setup": self.exists_at_setup,
            "origin": self.origin,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "LandlockRule":
        return cls(
            path=data["path"],
            access_mask=int(data["access_mask"]),
            exists_at_setup=bool(data.get("exists_at_setup", True)),
            origin=data.get("origin", ""),
        )


def _union_mask(rules: Iterable[LandlockRule]) -> int:
    mask = 0
    for rule in rules:
        mask |= rule.access_mask
    return mask


@dataclass
class LandlockProfile:
    """A Landlock ruleset: one layer of inode-bound PathBeneath rules."""

    abi_version: int = 5
    handled_access_fs: int = ALL_HANDLED
    rules: tuple[LandlockRule, ...] = ()
    #: See the module docstring: semantics assumed when REFER is unhandled.
    unhandled_refer_mode: str = "unrestricted"
    name: str = "landlock-ruleset"
    notes: str = ""

    # -- structure ---------------------------------------------------------
    def installed_rules(self) -> tuple[LandlockRule, ...]:
        return tuple(r for r in self.rules if r.installed)

    def dropped_rules(self) -> tuple[LandlockRule, ...]:
        return tuple(r for r in self.rules if not r.installed)

    @property
    def refer_handled(self) -> bool:
        return bool(self.handled_access_fs & LandlockAccess.REFER)

    def handles(self, access: int) -> bool:
        return bool(self.handled_access_fs & access)

    # -- static (setup-time tree) evaluation --------------------------------
    def covering_rules(self, path: str) -> tuple[LandlockRule, ...]:
        """Installed ancestors and self, shallowest first, preserving ties."""
        path = normalize_path(path)
        rules = (r for r in self.installed_rules() if is_under(path, r.path))
        return tuple(sorted(rules, key=lambda r: path_depth(r.path)))

    def nearest_rule(self, path: str) -> LandlockRule | None:
        """Deepest installed rule whose path is an ancestor-or-self of *path*."""
        path = normalize_path(path)
        best: LandlockRule | None = None
        best_depth = -1
        for rule in self.installed_rules():
            rp = normalize_path(rule.path)
            if is_under(path, rp) and path_depth(rp) > best_depth:
                best = rule
                best_depth = path_depth(rp)
        return best

    def effective_mask(self, path: str) -> int:
        """Raw union before projecting onto the ruleset's handled rights."""
        return _union_mask(self.covering_rules(path))

    def _handled_grants(self, path: str) -> tuple[int, str]:
        """Project the raw union and retain its ordered rule paths for diagnostics."""
        rules = self.covering_rules(path)
        paths = ", ".join(r.path for r in rules) or "(none)"
        return _union_mask(rules) & self.handled_access_fs, paths

    def explain(self, path: str, access: int) -> tuple[bool, str]:
        """Check every requested, handled bit against the same layer union."""
        names = "|".join(access_mask_names(access)) or f"0x{access:x}"
        required = access & self.handled_access_fs
        if (access & LandlockAccess.REFER and not self.refer_handled
                and self.unhandled_refer_mode == "exdev"):
            return False, "EXDEV: REFER unhandled for cross-directory rename"
        if not required:
            return True, f"{names} not in handled_access_fs (unrestricted)"
        mask, paths = self._handled_grants(path)
        missing = required & ~mask
        evidence = f" (PathBeneath rules on {paths})"
        if missing:
            denied = "|".join(access_mask_names(missing)) or f"0x{missing:x}"
            return False, f"{denied} denied at {path}" + evidence
        return True, f"{names} permitted at {path}" + evidence

    def permits(self, path: str, access: int) -> bool:
        return self.explain(path, access)[0]

    # -- REFER monotonicity --------------------------------------------------
    def refer_rename_allowed(self, src_dir: str, dst_dir: str) -> tuple[bool, str]:
        """Decide a cross-directory ``rename`` between two parent directories.

        Same-directory renames need no ``REFER``. When handled, ``REFER`` must
        be granted on both hierarchies and the destination's handled rights
        must be a subset of the source's. Creation and removal checks are separate.
        """
        src_dir = normalize_path(src_dir)
        dst_dir = normalize_path(dst_dir)
        if src_dir == dst_dir:
            return True, "same-directory rename: REFER not required"
        if not self.refer_handled:
            if self.unhandled_refer_mode == "exdev":
                return False, "EXDEV: REFER unhandled for cross-directory rename"
            return True, "REFER unhandled: cross-directory rename not restricted by ruleset"
        src_mask, src_paths = self._handled_grants(src_dir)
        dst_mask, dst_paths = self._handled_grants(dst_dir)
        evidence = f" (source rules on {src_paths}, destination rules on {dst_paths})"
        if not (src_mask & dst_mask & LandlockAccess.REFER):
            return False, "REFER not granted on both hierarchies" + evidence
        gained = dst_mask & ~src_mask
        if gained:
            names = "|".join(access_mask_names(gained)) or f"0x{gained:x}"
            return False, f"REFER monotonicity violation, destination would gain {names}" + evidence
        return True, "REFER permitted, destination grants no additional handled rights" + evidence

    # -- serialisation -------------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "backend": "landlock",
            "name": self.name,
            "abi_version": self.abi_version,
            "handled_access_fs": self.handled_access_fs,
            "handled_access_names": list(access_mask_names(self.handled_access_fs)),
            "rules": [r.to_dict() for r in self.rules],
            "unhandled_refer_mode": self.unhandled_refer_mode,
            "notes": self.notes,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "LandlockProfile":
        return cls(
            abi_version=int(data.get("abi_version", 5)),
            handled_access_fs=int(data.get("handled_access_fs", ALL_HANDLED)),
            rules=tuple(LandlockRule.from_dict(r) for r in data.get("rules", [])),
            unhandled_refer_mode=data.get("unhandled_refer_mode", "unrestricted"),
            name=data.get("name", "landlock-ruleset"),
            notes=data.get("notes", ""),
        )

    def with_rules(self, extra: Iterable[LandlockRule]) -> "LandlockProfile":
        return LandlockProfile(
            abi_version=self.abi_version,
            handled_access_fs=self.handled_access_fs,
            rules=self.rules + tuple(extra),
            unhandled_refer_mode=self.unhandled_refer_mode,
            name=self.name,
            notes=self.notes,
        )

    def without_refer(self) -> "LandlockProfile":
        return LandlockProfile(
            abi_version=self.abi_version,
            handled_access_fs=self.handled_access_fs & ~LandlockAccess.REFER,
            rules=self.rules,
            unhandled_refer_mode=self.unhandled_refer_mode,
            name=self.name + "-no-refer",
            notes=self.notes,
        )
