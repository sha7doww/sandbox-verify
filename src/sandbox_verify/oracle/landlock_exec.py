"""Stdlib-only Linux Landlock UAPI ctypes executor and CLI wrapper.

Reuses ABI v1-v5 bitmasks and structure layouts from
``sandbox_verify.oracle.landlock_helper``. On non-Linux hosts, ``--dry-run``
validates plans offline without issuing syscalls, while live enforcement raises
``PlatformUnsupportedError``.

Two enforcement modes are available:

``--in-process-script PATH``
    Read and compile ``PATH`` and import every standard-library module the
    replay driver needs, *then* enforce the plan, *then* run the compiled code
    in this process. Required whenever the ruleset withholds read or execute
    from the interpreter or the driver, because ``landlock_restrict_self``
    restricts the calling process itself and a later ``execvp`` would die with
    ``EACCES`` before the driver could run.

``-- CMD ...``
    Enforce the plan and then ``execvp`` the trailing command. Kept for
    callers whose ruleset still grants execute on the target binary.
"""

from __future__ import annotations

import argparse
import ctypes
import errno
import importlib
import json
import os
from pathlib import Path
import platform
import sys
from types import CodeType
from typing import Any, Callable, Iterable

from .landlock_helper import (
    LANDLOCK_ACCESS_FS_EXECUTE,
    LANDLOCK_ACCESS_FS_IOCTL_DEV,
    LANDLOCK_ACCESS_FS_MAKE_BLOCK,
    LANDLOCK_ACCESS_FS_MAKE_CHAR,
    LANDLOCK_ACCESS_FS_MAKE_DIR,
    LANDLOCK_ACCESS_FS_MAKE_FIFO,
    LANDLOCK_ACCESS_FS_MAKE_REG,
    LANDLOCK_ACCESS_FS_MAKE_SOCK,
    LANDLOCK_ACCESS_FS_MAKE_SYM,
    LANDLOCK_ACCESS_FS_READ_DIR,
    LANDLOCK_ACCESS_FS_READ_FILE,
    LANDLOCK_ACCESS_FS_REFER,
    LANDLOCK_ACCESS_FS_REMOVE_DIR,
    LANDLOCK_ACCESS_FS_REMOVE_FILE,
    LANDLOCK_ACCESS_FS_TRUNCATE,
    LANDLOCK_ACCESS_FS_WRITE_FILE,
    LandlockPathBeneathAttr,
    LandlockRulesetAttr,
    LandlockRulesetAttrV1,
    build_landlock_plan,
    fs_mask_for_abi,
)

PR_SET_NO_NEW_PRIVS = 38
LANDLOCK_RULE_PATH_BENEATH = 1
LANDLOCK_CREATE_RULESET_VERSION = 1 << 0

# asm-generic Linux values shared by both x86_64 and aarch64.
LINUX_O_PATH = 0o10000000
LINUX_O_CLOEXEC = 0o2000000

SYSCALL_NUMBERS: dict[str, dict[str, int]] = {
    "x86_64": {
        "landlock_create_ruleset": 444,
        "landlock_add_rule": 445,
        "landlock_restrict_self": 446,
    },
    "aarch64": {
        "landlock_create_ruleset": 444,
        "landlock_add_rule": 445,
        "landlock_restrict_self": 446,
    },
}

_ARCH_ALIASES = {
    "x86_64": "x86_64",
    "amd64": "x86_64",
    "aarch64": "aarch64",
    "arm64": "aarch64",
}

# Every standard-library module the materialized replay driver can reach. They
# are imported before `landlock_restrict_self`, because a deny-all ruleset
# blocks the import machinery from reading any further `.py`/`.so` file.
REPLAY_PRELOAD_MODULES: tuple[str, ...] = (
    "ctypes",
    "errno",
    "fcntl",
    "hashlib",
    "json",
    "os",
    "pathlib",
    "stat",
    "struct",
    "sys",
)

__all__ = [
    "LANDLOCK_ACCESS_FS_EXECUTE",
    "LANDLOCK_ACCESS_FS_IOCTL_DEV",
    "LANDLOCK_ACCESS_FS_MAKE_BLOCK",
    "LANDLOCK_ACCESS_FS_MAKE_CHAR",
    "LANDLOCK_ACCESS_FS_MAKE_DIR",
    "LANDLOCK_ACCESS_FS_MAKE_FIFO",
    "LANDLOCK_ACCESS_FS_MAKE_REG",
    "LANDLOCK_ACCESS_FS_MAKE_SOCK",
    "LANDLOCK_ACCESS_FS_MAKE_SYM",
    "LANDLOCK_ACCESS_FS_READ_DIR",
    "LANDLOCK_ACCESS_FS_READ_FILE",
    "LANDLOCK_ACCESS_FS_REFER",
    "LANDLOCK_ACCESS_FS_REMOVE_DIR",
    "LANDLOCK_ACCESS_FS_REMOVE_FILE",
    "LANDLOCK_ACCESS_FS_TRUNCATE",
    "LANDLOCK_ACCESS_FS_WRITE_FILE",
    "LANDLOCK_CREATE_RULESET_VERSION",
    "LANDLOCK_RULE_PATH_BENEATH",
    "LINUX_O_CLOEXEC",
    "LINUX_O_PATH",
    "LandlockPathBeneathAttr",
    "LandlockRulesetAttr",
    "LandlockRulesetAttrV1",
    "PR_SET_NO_NEW_PRIVS",
    "PlatformUnsupportedError",
    "REPLAY_PRELOAD_MODULES",
    "SYSCALL_NUMBERS",
    "apply_landlock_plan",
    "build_landlock_plan",
    "build_ruleset_attr",
    "enforce_plan",
    "execute_script_in_process",
    "fs_mask_for_abi",
    "get_syscall_numbers",
    "load_replay_code",
    "main",
    "normalize_arch",
    "normalize_exec_plan",
    "preload_replay_modules",
    "run_replay_code",
]


class PlatformUnsupportedError(RuntimeError):
    """Raised when Linux Landlock enforcement is requested on a non-Linux host."""


def normalize_arch(arch: str | None = None) -> str:
    """Normalize machine architecture names to ``x86_64`` or ``aarch64``."""
    raw = (arch if arch is not None else platform.machine()).strip().lower()
    if raw not in _ARCH_ALIASES:
        raise ValueError(f"unsupported Landlock architecture {raw!r}; expected x86_64 or aarch64")
    return _ARCH_ALIASES[raw]


def get_syscall_numbers(arch: str | None = None) -> dict[str, int]:
    """Return Landlock syscall numbers for ``x86_64`` or ``aarch64``."""
    return dict(SYSCALL_NUMBERS[normalize_arch(arch)])


def normalize_exec_plan(config: dict[str, Any]) -> dict[str, Any]:
    """Validate an execution plan via ``build_landlock_plan``.

    Supports optional execution metadata ``ruleset_omitted`` (bool) and
    ``omitted_reason`` (str) for modeling empty-policy fail-open compilers that
    return ``Ok(None)`` without installing a kernel ruleset.
    """
    if not isinstance(config, dict):
        raise ValueError("Landlock plan must be a JSON object")

    core = dict(config)
    ruleset_omitted = core.pop("ruleset_omitted", False)
    omitted_reason = core.pop("omitted_reason", None)
    if not isinstance(ruleset_omitted, bool):
        raise ValueError("ruleset_omitted must be a boolean")
    if omitted_reason is not None and not isinstance(omitted_reason, str):
        raise ValueError("omitted_reason must be a string")

    if ruleset_omitted and core.get("handled_access_fs") == 0:
        core.pop("handled_access_fs")

    plan = build_landlock_plan(core)
    if ruleset_omitted:
        plan["ruleset_omitted"] = True
        if omitted_reason is not None:
            plan["omitted_reason"] = omitted_reason
    return plan


def build_ruleset_attr(plan: dict[str, Any]) -> tuple[ctypes.Structure, int]:
    """Build the UAPI ``landlock_ruleset_attr`` struct matching ``plan['abi']``."""
    normalized = normalize_exec_plan(plan)
    abi = normalized["abi"]
    handled = normalized["handled_access_fs"]
    if abi < 4:
        attr: ctypes.Structure = LandlockRulesetAttrV1(handled)
    else:
        attr = LandlockRulesetAttr(handled, 0)
    return attr, ctypes.sizeof(attr)


def _read_errno(libc: Any) -> int:
    if isinstance(libc, ctypes.CDLL):
        err = ctypes.get_errno()
        return err if err else errno.EPERM
    mock_err = getattr(libc, "last_errno", None)
    if isinstance(mock_err, int) and mock_err > 0:
        return mock_err
    err = ctypes.get_errno()
    return err if err else errno.EPERM


def apply_landlock_plan(
    plan: dict[str, Any],
    *,
    platform_name: str | None = None,
    arch: str | None = None,
    libc: Any = None,
    opener: Callable[[str, int], int] | None = None,
    closer: Callable[[int], None] | None = None,
) -> dict[str, Any]:
    """Apply a validated Landlock filesystem ruleset to the current process.

    On non-Linux platforms, raises ``PlatformUnsupportedError``.
    When ``plan.get("ruleset_omitted")`` is True on Linux, skips kernel
    restriction and records the omission in the returned metadata dictionary.
    """
    normalized = normalize_exec_plan(plan)
    plat = platform_name if platform_name is not None else platform.system()
    if plat != "Linux":
        raise PlatformUnsupportedError(f"Landlock requires Linux (got {plat})")

    resolved_arch = normalize_arch(normalized.get("arch") or arch or platform.machine())
    syscalls = get_syscall_numbers(resolved_arch)
    attr, attr_size = build_ruleset_attr(normalized)

    if normalized.get("ruleset_omitted", False):
        return {
            "applied": False,
            "ruleset_omitted": True,
            "omitted_reason": normalized.get("omitted_reason", "ruleset_omitted"),
            "abi": normalized["abi"],
            "arch": resolved_arch,
            "handled_access_fs": normalized["handled_access_fs"],
            "rules_added": 0,
            "ruleset_attr_size": attr_size,
            "syscalls": syscalls,
        }

    if libc is None:
        libc = ctypes.CDLL(None, use_errno=True)
    if isinstance(libc, ctypes.CDLL):
        libc.prctl.argtypes = [
            ctypes.c_int,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
            ctypes.c_ulong,
        ]
        libc.prctl.restype = ctypes.c_int
        libc.syscall.restype = ctypes.c_long

    open_fn = opener if opener is not None else os.open
    close_fn = closer if closer is not None else os.close
    open_flags = getattr(os, "O_PATH", LINUX_O_PATH) | getattr(os, "O_CLOEXEC", LINUX_O_CLOEXEC)

    if isinstance(libc, ctypes.CDLL):
        ctypes.set_errno(0)
    prctl_rc = int(libc.prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0))
    if prctl_rc != 0:
        err = _read_errno(libc)
        raise OSError(err, f"prctl(PR_SET_NO_NEW_PRIVS) failed: {os.strerror(err)}")

    if isinstance(libc, ctypes.CDLL):
        ctypes.set_errno(0)
    ruleset_fd = int(
        libc.syscall(
            ctypes.c_long(syscalls["landlock_create_ruleset"]),
            ctypes.byref(attr),
            ctypes.c_size_t(attr_size),
            ctypes.c_uint32(0),
        )
    )
    if ruleset_fd < 0:
        err = _read_errno(libc)
        raise OSError(err, f"landlock_create_ruleset failed: {os.strerror(err)}")

    rules_added = 0
    try:
        for rule in normalized["rules"]:
            parent_fd = open_fn(rule["path"], open_flags)
            try:
                path_attr = LandlockPathBeneathAttr(rule["allowed_access"], parent_fd)
                if isinstance(libc, ctypes.CDLL):
                    ctypes.set_errno(0)
                add_rc = int(
                    libc.syscall(
                        ctypes.c_long(syscalls["landlock_add_rule"]),
                        ctypes.c_int(ruleset_fd),
                        ctypes.c_uint32(LANDLOCK_RULE_PATH_BENEATH),
                        ctypes.byref(path_attr),
                        ctypes.c_uint32(0),
                    )
                )
                if add_rc < 0:
                    err = _read_errno(libc)
                    raise OSError(
                        err,
                        f"landlock_add_rule failed for {rule['path']!r}: {os.strerror(err)}",
                    )
                rules_added += 1
            finally:
                close_fn(parent_fd)

        if isinstance(libc, ctypes.CDLL):
            ctypes.set_errno(0)
        restrict_rc = int(
            libc.syscall(
                ctypes.c_long(syscalls["landlock_restrict_self"]),
                ctypes.c_int(ruleset_fd),
                ctypes.c_uint32(0),
            )
        )
        if restrict_rc < 0:
            err = _read_errno(libc)
            raise OSError(err, f"landlock_restrict_self failed: {os.strerror(err)}")
    finally:
        close_fn(ruleset_fd)

    return {
        "applied": True,
        "ruleset_omitted": False,
        "abi": normalized["abi"],
        "arch": resolved_arch,
        "handled_access_fs": normalized["handled_access_fs"],
        "rules_added": rules_added,
        "ruleset_attr_size": attr_size,
        "syscalls": syscalls,
    }


def preload_replay_modules(modules: Iterable[str] | None = None) -> list[str]:
    """Import every module the replay driver needs before any restriction.

    Python resolves ``import`` lazily by reading files, so a module first
    touched *after* ``landlock_restrict_self`` would raise ``PermissionError``
    under a deny-all ruleset. Importing them up front leaves only already
    resident ``sys.modules`` entries for the driver to bind.
    """
    names = tuple(modules) if modules is not None else REPLAY_PRELOAD_MODULES
    loaded: list[str] = []
    for name in names:
        importlib.import_module(name)
        loaded.append(name)
    return loaded


def load_replay_code(script_path: str | Path) -> CodeType:
    """Read and compile a replay driver while the filesystem is still readable."""
    path = Path(script_path)
    source = path.read_text(encoding="utf-8")
    return compile(source, str(path), "exec")


def enforce_plan(plan: dict[str, Any], **apply_kwargs: Any) -> dict[str, Any]:
    """Install the plan's ruleset, or record that the plan installs none.

    A plan carrying ``ruleset_omitted`` models a compiler that returned
    ``Ok(None)``: no ``prctl`` and no Landlock syscall is issued, so the host
    needs no Landlock support at all and the trace runs unconfined. Any other
    plan is handed to :func:`apply_landlock_plan`, which still requires Linux.
    """
    normalized = normalize_exec_plan(plan)
    if normalized.get("ruleset_omitted", False):
        return {
            "applied": False,
            "ruleset_omitted": True,
            "omitted_reason": normalized.get("omitted_reason", "ruleset_omitted"),
            "abi": normalized["abi"],
            "handled_access_fs": normalized["handled_access_fs"],
            "rules_added": 0,
        }
    return apply_landlock_plan(normalized, **apply_kwargs)


def run_replay_code(code: CodeType, script_path: str | Path) -> None:
    """Run a compiled replay driver in this process as ``__main__``."""
    # `exec` installs the real builtins when the namespace omits them.
    namespace: dict[str, Any] = {"__name__": "__main__", "__file__": str(script_path)}
    exec(code, namespace)
    sys.stdout.flush()


def execute_script_in_process(
    script_path: str | Path,
    plan: dict[str, Any],
    **apply_kwargs: Any,
) -> dict[str, Any]:
    """Load, enforce, then run a replay driver without ever calling ``exec*``.

    The ordering is the whole point: source and standard-library modules are
    resident *before* the ruleset lands, so a deny-all or workspace-only
    ruleset still lets the driver emit its ``StepOutcome`` JSON while every
    filesystem step meets a real kernel decision.
    """
    code = load_replay_code(script_path)
    preload_replay_modules()
    enforcement = enforce_plan(plan, **apply_kwargs)
    run_replay_code(code, script_path)
    return enforcement


def _split_cli_argv(argv: list[str]) -> tuple[list[str], list[str]]:
    if "--" in argv:
        sep = argv.index("--")
        return argv[:sep], argv[sep + 1 :]
    return argv, []


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    flag_args, cmd_args = _split_cli_argv(raw_argv)

    parser = argparse.ArgumentParser(
        prog="python -m sandbox_verify.oracle.landlock_exec",
        description="Validate or apply a Linux Landlock plan and exec a target command.",
    )
    parser.add_argument(
        "--plan-file",
        type=Path,
        required=True,
        help="Path to a JSON file containing the Landlock plan.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate the plan and print a JSON summary without issuing syscalls.",
    )
    parser.add_argument(
        "--in-process-script",
        type=Path,
        default=None,
        help=(
            "Load and compile this replay script, enforce the plan, then run the "
            "script in this process instead of exec'ing a command."
        ),
    )
    parser.add_argument(
        "trailing_cmd",
        nargs="*",
        help="Optional command when '--' separator is not used.",
    )
    args = parser.parse_args(flag_args)
    command = cmd_args if cmd_args else list(args.trailing_cmd)

    if args.in_process_script is not None and command and not args.dry_run:
        sys.stderr.write(
            "landlock_exec error: --in-process-script cannot be combined with a command\n"
        )
        return 2

    try:
        raw_plan = json.loads(args.plan_file.read_text(encoding="utf-8"))
        plan = normalize_exec_plan(raw_plan)
        _, attr_size = build_ruleset_attr(plan)
    except (OSError, ValueError, TypeError, json.JSONDecodeError) as exc:
        sys.stderr.write(f"landlock_exec plan error: {exc}\n")
        return 2

    if args.dry_run:
        summary = {
            "mode": "dry_run",
            "valid": True,
            "plan": plan,
            "ruleset_omitted": bool(plan.get("ruleset_omitted", False)),
            "ruleset_attr_size": attr_size,
            "path_beneath_attr_size": ctypes.sizeof(LandlockPathBeneathAttr),
            "pr_set_no_new_privs": PR_SET_NO_NEW_PRIVS,
            "syscalls": SYSCALL_NUMBERS,
            "command": command,
            "in_process_script": (
                None if args.in_process_script is None else str(args.in_process_script)
            ),
            "preload_modules": list(REPLAY_PRELOAD_MODULES),
        }
        sys.stdout.write(json.dumps(summary, sort_keys=True, indent=2) + "\n")
        return 0

    if args.in_process_script is not None:
        try:
            code = load_replay_code(args.in_process_script)
        except (OSError, SyntaxError, ValueError, TypeError) as exc:
            sys.stderr.write(f"landlock_exec script error: {exc}\n")
            return 2
        try:
            preload_replay_modules()
            enforcement = enforce_plan(plan)
        except PlatformUnsupportedError as exc:
            sys.stderr.write(f"platform_unsupported: {exc}\n")
            return 71
        except (OSError, ImportError) as exc:
            sys.stderr.write(f"landlock_exec syscall error: {exc}\n")
            return 126
        # Diagnostics go to stderr so stdout stays a single StepOutcome array.
        sys.stderr.write(json.dumps({"enforcement": enforcement}, sort_keys=True) + "\n")
        sys.stderr.flush()
        run_replay_code(code, args.in_process_script)
        return 0

    if not command:
        sys.stderr.write("landlock_exec error: command is required after '--' in live mode\n")
        return 2

    try:
        apply_landlock_plan(plan)
    except PlatformUnsupportedError as exc:
        sys.stderr.write(f"platform_unsupported: {exc}\n")
        return 71
    except OSError as exc:
        sys.stderr.write(f"landlock_exec syscall error: {exc}\n")
        return 126

    os.execvp(command[0], command)
    return 127  # unreachable


if __name__ == "__main__":
    raise SystemExit(main())
