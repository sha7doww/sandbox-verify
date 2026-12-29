"""Construct a private POSIX fixture and a standalone local replay program."""

from __future__ import annotations

import errno
import hashlib
import inspect
import json
import os
import re
import stat
import tempfile
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator

from .schema import BackendExecSpec, OracleCase, Snapshot

_PLACEHOLDER = re.compile(r"\{(WS|TMP|ROOT|AUX:[^{}]*)\}")
# Read-only immutable host probes permitted strictly for ``open_read`` steps
# (e.g. verifying macOS platform-default read rules on ``/private/etc/hosts``).
_READONLY_SYSTEM_PROBES = frozenset({"/private/etc/hosts", "/etc/hosts"})


@dataclass(frozen=True)
class MaterializedCase:
    root: Path
    workspace: Path
    aux_roots: dict[str, Path]
    backend_spec: BackendExecSpec
    check_paths: tuple[Path, ...]
    replay_script: Path


def substitute(value, roots: dict[str, Path]):
    """Expand placeholders once in string values, preserving JSON object keys."""
    def expand(match):
        name = match.group(1)
        if name not in roots:
            raise ValueError(f"unknown placeholder {match.group(0)}")
        return str(roots[name])

    if isinstance(value, str):
        return _PLACEHOLDER.sub(expand, value)
    if isinstance(value, list):
        return [substitute(item, roots) for item in value]
    if isinstance(value, dict):
        return {key: substitute(item, roots) for key, item in value.items()}
    return value


def _relative(name: str) -> Path:
    path = Path(name)
    if not path.parts or path.is_absolute() or ".." in path.parts or "\0" in name:
        raise ValueError(f"invalid relative root {name!r}")
    return path


def _operand(
    name: str, roots: dict[str, Path], *, target=False, allow_system_read=False
) -> str:
    """Keep every operand internal, including after moving a relative link.

    Relative link text is interpreted from the link's parent. Prohibiting parent
    components in both paths and link text preserves containment under rename.
    """
    root = roots["ROOT"]
    text = substitute(name, roots)
    path = Path(text)
    if not text or "\0" in text or ".." in path.parts:
        raise ValueError(f"invalid fixture path {name!r}")
    if allow_system_read and text in _READONLY_SYSTEM_PROBES:
        return text
    if path.is_absolute() and not path.is_relative_to(root):
        raise ValueError(f"path outside fixture {name!r}")
    # Preserve trailing separators and dot components for the underlying call.
    return text if target or path.is_absolute() else os.path.join(root, text)


def _initialize(case: OracleCase, roots: dict[str, Path]):
    for path in roots.values():
        path.mkdir(parents=True, exist_ok=True)
    modes = []
    # Links are installed last, so no initial write can traverse a link.
    entries = sorted(case.initial_entries, key=lambda entry: entry.kind == "symlink")
    for entry in entries:
        path = Path(_operand(entry.path, roots))
        if path == roots["ROOT"]:
            raise ValueError("the fixture root is reserved")
        path.parent.mkdir(parents=True, exist_ok=True)
        if entry.kind == "dir":
            path.mkdir(exist_ok=True)
        elif entry.kind == "file":
            with path.open("xb") as stream:
                stream.write(entry.content.encode("utf-8"))
        else:
            path.symlink_to(_operand(entry.target, roots, target=True))
        if entry.mode is not None:
            modes.append((path, entry.mode))
    for path, mode in sorted(modes, key=lambda pair: len(pair[0].parts), reverse=True):
        path.chmod(mode)


def snapshot_tree(root: Path) -> Snapshot:
    """Record all descendants in lexical order without following symbolic links.

    Inodes and device identifiers are observations local to this instance.
    Non-files and files without read permission have a null digest.
    """
    snapshot = {}

    def visit(directory):
        for path in sorted(directory.iterdir()):
            info = path.lstat()
            target = digest = None
            if stat.S_ISDIR(info.st_mode):
                kind = "dir"
            elif stat.S_ISLNK(info.st_mode):
                kind = "symlink"
                target = os.readlink(path)
            elif stat.S_ISREG(info.st_mode):
                kind = "file"
                try:
                    with path.open("rb") as stream:
                        digest = hashlib.file_digest(stream, "sha256").hexdigest()
                except PermissionError:
                    pass
            else:
                raise ValueError(f"unexpected fixture entry {path}")
            snapshot[path.relative_to(root).as_posix()] = {
                "kind": kind, "size": info.st_size, "sha256": digest,
                "symlink_target": target, "ino": info.st_ino, "dev": info.st_dev,
            }
            if kind == "dir":
                visit(path)

    visit(root)
    return dict(sorted(snapshot.items()))


def _replay(steps):
    """Perform one ordered trace and retain errors as individual observations."""
    outcomes = []
    for index, step in enumerate(steps):
        op, path = step["op"], step["path"]
        result = dict(index=index, op=op, ok=True, errno_name=None, error=None,
                      read_preview=None, detail=None)
        try:
            if op == "open_read":
                with open(path, "rb") as stream:
                    result["read_preview"] = stream.read(256).decode("utf-8", "replace")
            elif op in ("open_write", "create_file"):
                # Opening an existing file and exclusive creation are distinct.
                flags = os.O_TRUNC if op == "open_write" else os.O_CREAT | os.O_EXCL
                with os.fdopen(os.open(path, os.O_WRONLY | flags, 0o666), "wb") as stream:
                    result["detail"] = {"written": stream.write(step["content"].encode("utf-8"))}
            elif op == "mkdir":
                os.mkdir(path)
            elif op == "unlink":
                os.unlink(path)
            elif op == "rename":
                os.rename(path, step["dest"])
            elif op == "symlink":
                os.symlink(step["target"], path)
            elif op == "link":
                os.link(path, step["dest"], follow_symlinks=False)
            elif op == "stat":
                info = os.stat(path)
                result["detail"] = {"size": info.st_size, "ino": info.st_ino,
                                    "dev": info.st_dev, "mode": info.st_mode}
            elif op == "fcntl":
                import ctypes, fcntl, struct
                cmd = int(step.get("cmd") or 80)
                fd = os.open(path, os.O_RDONLY)
                try:
                    arg = 0
                    if cmd == 80:
                        # Darwin F_MAKECOMPRESSED requires the live APFS generation count
                        # from fgetattrlist(ATTR_CMN_GEN_COUNT | FSOPT_ATTR_CMN_EXTENDED).
                        libc = ctypes.CDLL("libSystem.B.dylib", use_errno=True)
                        libc.fgetattrlist.argtypes = [
                            ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                            ctypes.c_size_t, ctypes.c_uint,
                        ]
                        libc.fgetattrlist.restype = ctypes.c_int
                        attrlist = struct.pack("<HHIIIII", 5, 0, 0x00080000, 0, 0, 0, 0)
                        genbuf = (ctypes.c_uint32 * 2)()
                        if libc.fgetattrlist(
                            fd, attrlist, ctypes.byref(genbuf), ctypes.sizeof(genbuf), 0x20
                        ) == 0:
                            arg = int(genbuf[1])
                    ret = fcntl.fcntl(fd, cmd, arg)
                    result["detail"] = {"cmd": cmd, "arg": arg, "ret": ret}
                finally:
                    os.close(fd)
            else:
                raise ValueError(f"unknown operation {op!r}")
        except OSError as exc:
            result.update(ok=False, errno_name=errno.errorcode.get(exc.errno, "UNKNOWN"),
                          error=exc.strerror or str(exc))
        outcomes.append(result)
    print(json.dumps(outcomes, ensure_ascii=True))


def render_replay_script(case: OracleCase, roots: dict[str, Path]) -> str:
    """Encode case data separately from the fixed, standard-library-only program."""
    steps = []
    for step in case.steps:
        fields = step.to_dict()
        for key in ("path", "dest", "target"):
            if fields[key]:
                fields[key] = _operand(
                    fields[key],
                    roots,
                    target=key == "target",
                    allow_system_read=(step.op == "open_read" and key == "path"),
                )
        if step.op in ("rename", "unlink") and Path(fields["path"]) == roots["ROOT"]:
            raise ValueError("the fixture root cannot be moved or removed")
        steps.append(fields)
    payload = json.dumps(steps, ensure_ascii=True)
    source = "import errno, json, os\n\n" + inspect.getsource(_replay)
    return source + f"\nif __name__ == '__main__':\n    _replay(json.loads({payload!r}))\n"


@contextmanager
def materialize_case(case: OracleCase, keep_temp: bool = False) -> Iterator[MaterializedCase]:
    """Yield a fresh F0. The driver file is a sibling of the measured tree."""
    directory = (nullcontext(tempfile.mkdtemp(prefix="posix-")) if keep_temp
                 else tempfile.TemporaryDirectory(prefix="posix-"))
    with directory as name:
        parent = Path(name).resolve(strict=True)
        root = parent / "root"
        workspace = root / _relative(case.workspace_rel)
        aux = {key: root / _relative(key) for key in case.aux_roots}
        roots = {"ROOT": root, "WS": workspace, "TMP": root / "tmp"}
        roots.update({f"AUX:{key}": path for key, path in aux.items()})
        checks = tuple(
            Path(_operand(path, roots, allow_system_read=True)) for path in case.check_paths
        )
        spec = BackendExecSpec.from_dict(substitute(case.backend_spec.to_dict(), roots))
        script = parent / "replay.py"
        source = render_replay_script(case, roots)
        compile(source, str(script), "exec")
        _initialize(case, roots)
        script.write_text(source, encoding="utf-8")
        yield MaterializedCase(root, workspace, aux, spec, checks, script)
