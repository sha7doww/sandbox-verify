"""Real Bubblewrap (`bwrap`) argv parser preserving exact mount sequence order.

Parses real `bwrap` command-line argument vectors (or shell-quoted command
strings) into `ParsedBwrapProfile` containing:
- Ordered `BwrapMountOp` entries (`--ro-bind`, `--bind`, `--dev-bind`,
  `--ro-bind-try`, `--bind-try`, `--dev-bind-try`, `--ro-bind-fd`, `--bind-fd`,
  `--tmpfs`, `--remount-ro`, `--symlink`, `--dev`, `--proc`, `--dir`, `--file`,
  `--mqueue`, `--bind-data`, `--ro-bind-data`, `--chmod`) with `--perms` and
  `--size` prefix modifiers attached to the immediately following mount op
- Structured `BwrapFlags` (namespaces, lifecycle, capabilities, seccomp, env, uid/gid)
- Wrapped inner command after `--` (or first positional argument)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import shlex
from typing import Sequence

from sandbox_verify.extractors.ast_types import (
    BwrapFlags,
    BwrapMountOp,
    ParsedBwrapProfile,
)


class BwrapParseError(ValueError):
    """Raised when a `bwrap` argument vector is malformed or truncated."""


@dataclass
class DiagnosedBwrapProfile(ParsedBwrapProfile):
    """Partial parse. Unknown option arities require review before use."""

    diagnostics: list[dict] = field(default_factory=list)

    def to_dict(self) -> dict:
        return {**super().to_dict(), "diagnostics": self.diagnostics}

    @classmethod
    def from_dict(cls, data: dict) -> DiagnosedBwrapProfile:
        profile = super().from_dict(data)
        profile.diagnostics = list(data.get("diagnostics", ()))
        return profile


# Mount operations taking 2 arguments: (src_or_fd_or_target, dest)
TWO_ARG_MOUNT_OPS: frozenset[str] = frozenset(
    {
        "--ro-bind",
        "--bind",
        "--dev-bind",
        "--ro-bind-try",
        "--bind-try",
        "--dev-bind-try",
        "--ro-bind-fd",
        "--bind-fd",
        "--symlink",
        "--file",
        "--bind-data",
        "--ro-bind-data",
        "--chmod",
    }
)

# Mount operations taking 1 argument: (dest,)
ONE_ARG_MOUNT_OPS: frozenset[str] = frozenset(
    {
        "--tmpfs",
        "--remount-ro",
        "--dev",
        "--proc",
        "--dir",
        "--mqueue",
    }
)

# 0-argument boolean flags mapped to BwrapFlags attributes
BOOL_FLAG_ATTRS: dict[str, str] = {
    "--unshare-all": "unshare_all",
    "--unshare-user": "unshare_user",
    "--unshare-user-try": "unshare_user_try",
    "--unshare-ipc": "unshare_ipc",
    "--unshare-pid": "unshare_pid",
    "--unshare-net": "unshare_net",
    "--unshare-uts": "unshare_uts",
    "--unshare-cgroup": "unshare_cgroup",
    "--unshare-cgroup-try": "unshare_cgroup_try",
    "--share-net": "share_net",
    "--die-with-parent": "die_with_parent",
    "--new-session": "new_session",
    "--disable-userns": "disable_userns",
    "--as-pid-1": "as_pid_1",
    "--clearenv": "clearenv",
}

# Known auxiliary single-arg flags preserved in `extra_flags`
AUX_ONE_ARG_FLAGS: frozenset[str] = frozenset(
    {
        "--block-fd",
        "--userns-block-fd",
        "--info-fd",
        "--json-status-fd",
        "--sync-fd",
        "--pidns",
        "--userns",
        "--userns2",
        "--lock-file",
        "--exec-label",
        "--file-label",
        "--verify-fd-mount",
    }
)


def _is_bwrap_binary(token: str) -> bool:
    if token.startswith("-"):
        return False
    name = Path(token).name
    return name == "bwrap" or name.startswith("bwrap")


def parse_bwrap_argv(argv: Sequence[str]) -> ParsedBwrapProfile:
    """Parse argv with or without the leading binary.

    Unknown options yield a partial DiagnosedBwrapProfile. Its diagnostics
    contain token indices and ambiguous operands. Only an explicit separator
    resolves a command adjacent to an option of unknown arity.
    """
    raw = [str(a) for a in argv]
    binary = "bwrap"
    idx = 0

    if raw and _is_bwrap_binary(raw[0]):
        binary = raw[0]
        idx = 1

    mounts: list[BwrapMountOp] = []
    flags = BwrapFlags()
    command: list[str] = []
    diagnostics = []

    pending_perms: str | None = None
    pending_size: int | None = None

    def require_args(flag: str, count: int) -> list[str]:
        nonlocal idx
        if idx + count >= len(raw):
            raise BwrapParseError(
                f"bwrap option {flag!r} at index {idx} requires {count} argument(s)"
            )
        vals = raw[idx + 1 : idx + 1 + count]
        if (flag in TWO_ARG_MOUNT_OPS or flag in ONE_ARG_MOUNT_OPS
                or flag in ("--perms", "--size")) and any(v.startswith("--") for v in vals):
            raise BwrapParseError(f"Missing operand for {flag!r} before another option")
        idx += 1 + count
        return vals

    while idx < len(raw):
        tok = raw[idx]

        if tok == "--":
            command = raw[idx + 1 :]
            break

        if not tok.startswith("-"):
            # First positional argument starts the inner command.
            command = raw[idx:]
            break

        # Prefix modifiers applying to the next mount op
        if tok == "--perms":
            if pending_perms is not None:
                raise BwrapParseError("Duplicate pending --perms modifier")
            (perms_val,) = require_args(tok, 1)
            pending_perms = perms_val
            continue

        if tok == "--size":
            if pending_size is not None:
                raise BwrapParseError("Duplicate pending --size modifier")
            (size_val,) = require_args(tok, 1)
            try:
                pending_size = int(size_val)
            except ValueError as exc:
                raise BwrapParseError(
                    f"Invalid integer for --size: {size_val!r}"
                ) from exc
            continue

        # 2-argument mount ops
        if tok in TWO_ARG_MOUNT_OPS:
            src, dest = require_args(tok, 2)
            mounts.append(
                BwrapMountOp(
                    op=tok,
                    src=src,
                    dest=dest,
                    perms=pending_perms,
                    size=pending_size,
                    order=len(mounts),
                )
            )
            pending_perms = None
            pending_size = None
            continue

        # 1-argument mount ops
        if tok in ONE_ARG_MOUNT_OPS:
            (dest,) = require_args(tok, 1)
            mounts.append(
                BwrapMountOp(
                    op=tok,
                    src=None,
                    dest=dest,
                    perms=pending_perms,
                    size=pending_size,
                    order=len(mounts),
                )
            )
            pending_perms = None
            pending_size = None
            continue

        # Boolean namespace/lifecycle flags
        if tok in BOOL_FLAG_ATTRS:
            setattr(flags, BOOL_FLAG_ATTRS[tok], True)
            idx += 1
            continue

        # Parameterized flags
        if tok == "--chdir":
            (flags.chdir,) = require_args(tok, 1)
            continue

        if tok == "--uid":
            (uid_str,) = require_args(tok, 1)
            try:
                flags.uid = int(uid_str)
            except ValueError as exc:
                raise BwrapParseError(f"Invalid integer for --uid: {uid_str!r}") from exc
            continue

        if tok == "--gid":
            (gid_str,) = require_args(tok, 1)
            try:
                flags.gid = int(gid_str)
            except ValueError as exc:
                raise BwrapParseError(f"Invalid integer for --gid: {gid_str!r}") from exc
            continue

        if tok == "--hostname":
            (flags.hostname,) = require_args(tok, 1)
            continue

        if tok in ("--seccomp", "--add-seccomp-fd"):
            (fd_val,) = require_args(tok, 1)
            flags.seccomp_fds.append(fd_val)
            continue

        if tok == "--cap-drop":
            (cap_val,) = require_args(tok, 1)
            flags.cap_drop.append(cap_val)
            continue

        if tok == "--cap-add":
            (cap_val,) = require_args(tok, 1)
            flags.cap_add.append(cap_val)
            continue

        if tok == "--setenv":
            var_name, var_val = require_args(tok, 2)
            flags.setenv.append((var_name, var_val))
            continue

        if tok == "--unsetenv":
            (var_name,) = require_args(tok, 1)
            flags.unsetenv.append(var_name)
            continue

        if tok == "--args":
            (fd_val,) = require_args(tok, 1)
            flags.args_fds.append(fd_val)
            continue

        if tok in AUX_ONE_ARG_FLAGS:
            (val,) = require_args(tok, 1)
            flags.extra_flags.append((tok, [val]))
            continue

        if tok in ("--assert-userns-disabled", "--level-prefix"):
            flags.extra_flags.append((tok, []))
            idx += 1
            continue

        # Arity is unknown. Preserve the ambiguous span up to the next
        # option without swallowing any following mounts or inventing a
        # positional command. An explicit -- always terminates option parsing.
        start = idx
        idx += 1
        if "=" not in tok:
            while idx < len(raw) and not raw[idx].startswith("-"):
                idx += 1
        operands = raw[start + 1 : idx]
        flags.extra_flags.append((tok, operands))
        diagnostics.append({"code": "unknown_flag", "flag": tok, "index": start,
                            "possible_operands": operands})

    if pending_perms is not None or pending_size is not None:
        raise BwrapParseError("Dangling --perms or --size modifier without a mount")
    if diagnostics:
        return DiagnosedBwrapProfile(binary, mounts, flags, command, raw, diagnostics)
    return ParsedBwrapProfile(
        binary=binary,
        mounts=mounts,
        flags=flags,
        command=command,
        raw_argv=raw,
    )


def parse_bwrap_shell_command(command_str: str) -> ParsedBwrapProfile:
    """Split a shell-quoted `bwrap` command string and parse its argv."""
    tokens = shlex.split(command_str)
    # If wrapped by `env ... bwrap ...`, advance to the `bwrap` token.
    for pos, tok in enumerate(tokens):
        if _is_bwrap_binary(tok):
            return parse_bwrap_argv(tokens[pos:])
    return parse_bwrap_argv(tokens)
