"""Offline representation of Linux Landlock filesystem ABI versions 1 through 5.

The field widths and alignment follow include/uapi/linux/landlock.h in Linux
6.10. The two supported little-endian targets have identical structure layouts.
No part of plan validation opens paths or queries the running kernel.
"""

from __future__ import annotations

import ctypes
from pathlib import PurePosixPath

LANDLOCK_ACCESS_FS_EXECUTE = 1 << 0
LANDLOCK_ACCESS_FS_WRITE_FILE = 1 << 1
LANDLOCK_ACCESS_FS_READ_FILE = 1 << 2
LANDLOCK_ACCESS_FS_READ_DIR = 1 << 3
LANDLOCK_ACCESS_FS_REMOVE_DIR = 1 << 4
LANDLOCK_ACCESS_FS_REMOVE_FILE = 1 << 5
LANDLOCK_ACCESS_FS_MAKE_CHAR = 1 << 6
LANDLOCK_ACCESS_FS_MAKE_DIR = 1 << 7
LANDLOCK_ACCESS_FS_MAKE_REG = 1 << 8
LANDLOCK_ACCESS_FS_MAKE_SOCK = 1 << 9
LANDLOCK_ACCESS_FS_MAKE_FIFO = 1 << 10
LANDLOCK_ACCESS_FS_MAKE_BLOCK = 1 << 11
LANDLOCK_ACCESS_FS_MAKE_SYM = 1 << 12
LANDLOCK_ACCESS_FS_REFER = 1 << 13
LANDLOCK_ACCESS_FS_TRUNCATE = 1 << 14
LANDLOCK_ACCESS_FS_IOCTL_DEV = 1 << 15

_BITS_BY_ABI = {1: 13, 2: 14, 3: 15, 4: 15, 5: 16}
_RIGHTS = {
    name.removeprefix("LANDLOCK_ACCESS_FS_"): value
    for name, value in globals().items() if name.startswith("LANDLOCK_ACCESS_FS_")
}


class LandlockRulesetAttrV1(ctypes.LittleEndianStructure):
    """Filesystem-only prefix for ABI 1 through 3."""

    _fields_ = [("handled_access_fs", ctypes.c_uint64)]


class LandlockRulesetAttr(ctypes.LittleEndianStructure):
    """ABI 4 and 5 include the network mask, left zero for filesystem plans."""

    _fields_ = [
        ("handled_access_fs", ctypes.c_uint64),
        ("handled_access_net", ctypes.c_uint64),
    ]


class LandlockPathBeneathAttr(ctypes.LittleEndianStructure):
    _pack_ = 1
    _fields_ = [
        ("allowed_access", ctypes.c_uint64),
        ("parent_fd", ctypes.c_int32),
    ]


def fs_mask_for_abi(abi: int) -> int:
    if type(abi) is not int or abi not in _BITS_BY_ABI:
        raise ValueError("Landlock ABI must be an integer from 1 to 5")
    return (1 << _BITS_BY_ABI[abi]) - 1


def _mask(value, supported, field):
    if isinstance(value, list):
        mask = 0
        for name in value:
            if not isinstance(name, str):
                raise ValueError(f"invalid access name in {field}")
            key = name.removeprefix("LANDLOCK_ACCESS_FS_")
            if key not in _RIGHTS:
                raise ValueError(f"unknown filesystem access {name!r}")
            mask |= _RIGHTS[key]
    elif type(value) is int:
        mask = value
    else:
        raise ValueError(f"{field} must be a bitmask or a list of access names")
    if mask <= 0 or mask & ~supported:
        raise ValueError(f"{field} must be a nonempty subset of {supported:#x}")
    return mask


def build_landlock_plan(config: dict) -> dict:
    """Normalize an offline description with abi, handled_access_fs, and rules.

    Each rule has an absolute path and allowed_access. Masks may be positive
    integers or arrays of symbolic names. Paths are checked lexically only.
    """
    if not isinstance(config, dict) or config.keys() - {"abi", "arch", "handled_access_fs", "rules"}:
        raise ValueError("invalid Landlock configuration fields")
    if "arch" in config and config["arch"] not in ("x86_64", "aarch64"):
        raise ValueError("expected x86_64 or aarch64")
    abi = config.get("abi", 5)
    supported = fs_mask_for_abi(abi)
    handled = _mask(config.get("handled_access_fs", supported), supported, "handled_access_fs")
    rules = config.get("rules", [])
    if not isinstance(rules, list):
        raise ValueError("rules must be an array")
    normalized = []
    for rule in rules:
        if not isinstance(rule, dict) or rule.keys() != {"path", "allowed_access"}:
            raise ValueError("a rule requires path and allowed_access")
        path = rule["path"]
        if (not isinstance(path, str) or "\x00" in path or not path.startswith("/")
                or path.startswith("//") or ".." in PurePosixPath(path).parts):
            raise ValueError("expected an absolute POSIX rule path without parent references")
        allowed = _mask(rule["allowed_access"], handled, "allowed_access")
        normalized.append({"path": path, "allowed_access": allowed})
    plan = {"abi": abi, "handled_access_fs": handled, "rules": normalized}
    if "arch" in config:
        plan["arch"] = config["arch"]
    return plan
