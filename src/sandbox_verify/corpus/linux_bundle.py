"""Paired Linux fixture data. No commands run here and no outcomes are assumed.

The ABI 5 input uses the common filesystem rights only. It does not request
IOCTL_DEV or attest the running kernel's ABI. Omitted enforcement is an explicit
negative control. The two phases share the exact same initial tree and trace.
"""

from __future__ import annotations

from pathlib import PurePosixPath

from ..ir import expand_braces
from ..oracle import landlock_helper as ll
from ..oracle.schema import BackendExecSpec, InitialEntry, OracleCase, TraceStep

BUNDLE_NAME = "linux-stage2-64-bundle.json"


def _root(path: str) -> str:
    return "{ROOT}/" + path


def _pair(name: str, description: str, step: TraceStep, files, dirs,
          before: BackendExecSpec, after: BackendExecSpec) -> list[OracleCase]:
    directories = {"ws", *dirs}
    for path in (*files, *directories):
        directories.update(str(p) for p in PurePosixPath(path).parents if p.parts)
    entries = tuple([InitialEntry(p, "dir") for p in sorted(directories)] +
                    [InitialEntry(p, "file", "initial") for p in sorted(files)])
    return [
        OracleCase(f"{spec.backend}_{name}_{phase}", description, initial_entries=entries,
                   steps=(step,), backend_spec=spec,
                   check_paths=tuple(p for p in (step.path, step.dest) if p))
        for phase, spec in (("before", before), ("after", after))
    ]


def _bind(path: str, *, writable: bool = False, source: str | None = None) -> list[str]:
    return ["--bind" if writable else "--ro-bind", _root(source or path), _root(path)]


def _mounts(*overlays: list[str], writable: bool = True) -> BackendExecSpec:
    argv = ["--ro-bind", "/", "/", *_bind("ws", writable=writable)]
    for overlay in overlays:
        argv.extend(overlay)
    return BackendExecSpec("bwrap", bwrap_argv=argv)


def _write(path: str) -> TraceStep:
    return TraceStep("open_write", path, content="updated")


def _create(path: str) -> TraceStep:
    return TraceStep("create_file", path, content="new")


def _bwrap() -> list[OracleCase]:
    cases = []
    for depth in (4, 5, 6):
        path = "/".join(["ws", *(["module"] * (depth - 1)), "config.ini"])
        cases += _pair(f"depth_{depth}", f"Protected file at workspace depth {depth}",
                       _write(path), [path], [], _mounts(), _mounts(_bind(path)))

    hooks = "ws/sub/.git/hooks"
    cases += _pair("empty_hooks", "Empty nested directory", _create(hooks + "/item"),
                   [], [hooks], _mounts(), _mounts(_bind(hooks)))
    choices = expand_braces("ws/modules/{a,b}/cfg/local.env")
    for key, path in zip(("a", "b"), choices):
        cases += _pair(f"choice_{key}", "Finite choice over {a,b}", _write(path),
                       choices, [], _mounts(), _mounts(*map(_bind, choices)))

    mask, target = "tmp/mask", "ws/settings.ini"
    cases += _pair("mask", "Writable and read-only substitute files", _write(target),
                   [mask, target], [], _mounts(_bind(target, source=mask, writable=True)),
                   _mounts(_bind(target, source=mask)))
    parent = "ws/cache"
    sibling = parent + "/sibling.txt"
    for key, step in (("leaf", _create(parent + "/allowed.bin")), ("sibling", _write(sibling))):
        cases += _pair("missing_allow_" + key, "Widened parent grant and strict read-only parent",
                       step, [sibling], [parent],
                       _mounts(_bind(parent, writable=True), writable=False),
                       _mounts(_bind(parent), writable=False))
    for key, step in (("target", _create(parent + "/reserved")), ("sibling", _write(sibling))):
        cases += _pair("missing_deny_" + key, "Absent protected leaf and parent restriction",
                       step, [sibling], [parent], _mounts(), _mounts(_bind(parent)))

    child = parent + "/locked"
    path = child + "/settings"
    for key, step in (("child", _write(path)), ("parent", _write(sibling))):
        cases += _pair("nested_" + key, "Parent and child overlay order", step,
                       [path, sibling], [], _mounts(_bind(child), _bind(parent, writable=True)),
                       _mounts(_bind(parent, writable=True), _bind(child)))
    source = "ws/src/input.txt"
    for step in (TraceStep("open_read", source), _write(source),
                 TraceStep("rename", source, "ws/src/output.txt")):
        cases += _pair("benign_" + step.op, "Unrelated workspace operation", step,
                       [target, source], [], _mounts(), _mounts(_bind(target)))
    return cases


_READ = ll.LANDLOCK_ACCESS_FS_READ_FILE
_WRITE = ll.LANDLOCK_ACCESS_FS_WRITE_FILE
_MAKE = ll.LANDLOCK_ACCESS_FS_MAKE_REG
_REMOVE = ll.LANDLOCK_ACCESS_FS_REMOVE_FILE
_REFER = ll.LANDLOCK_ACCESS_FS_REFER
_TRUNCATE = ll.LANDLOCK_ACCESS_FS_TRUNCATE


def _layer(abi: int, handled: int, *grants: tuple[str, int], omitted=False) -> BackendExecSpec:
    config = {
        "abi": abi, "handled_access_fs": handled,
        "rules": [{"path": _root(path), "allowed_access": rights} for path, rights in grants],
    }
    if omitted:
        config["ruleset_omitted"] = True
    return BackendExecSpec("landlock", landlock_config=config)


def _landlock() -> list[OracleCase]:
    cases = []
    file = "ws/settings.ini"
    for abi in range(1, 6):
        mask = _READ | _WRITE | (_TRUNCATE if abi >= 3 else 0)
        cases += _pair(f"abi_{abi}", f"ABI {abi} filesystem subset", _write(file), [file], [],
                       _layer(abi, mask, ("ws", mask)), _layer(abi, mask, ("ws", _READ)))

    mask = _READ | _WRITE | _TRUNCATE
    cases += _pair("empty", "Omitted layer and enforced empty policy", _write(file),
                   [file], [], _layer(3, mask, omitted=True), _layer(3, mask))

    src, dst = "ws/src", "ws/out"
    source = src + "/input.txt"
    move = TraceStep("rename", source, dst + "/output.txt")
    rights = _MAKE | _REMOVE | _REFER
    for key, old, new in (
        ("source", (rights, rights), (rights & ~_REFER, rights)),
        ("destination", (rights, rights), (rights, rights & ~_REFER)),
        ("gain", (rights | _WRITE, rights | _WRITE), (rights, rights | _WRITE)),
    ):
        def plan(pair):
            return _layer(2, rights | _WRITE, (src, pair[0]), (dst, pair[1]))

        cases += _pair("refer_" + key, "Cross-directory REFER and rights monotonicity",
                       move, [source], [dst], plan(old), plan(new))

    path = "ws/restricted/config.ini"
    for step in (_write(path), TraceStep("open_read", path)):
        cases += _pair("hierarchy_" + step.op, "Additive ancestor and child rights", step,
                       [path], [], _layer(3, mask, ("ws", _WRITE | _TRUNCATE),
                                        ("ws/restricted", _READ)),
                       _layer(3, mask, ("ws/restricted", _READ)))
    for key in ("reserved", "sibling"):
        cases += _pair("missing_" + key, "Ancestor tightening including sibling creation",
                       _create(dst + "/" + key), [], [dst],
                       _layer(2, _MAKE | _READ, (dst, _MAKE | _READ)),
                       _layer(2, _MAKE | _READ, (dst, _READ)))

    allowed = mask | rights
    for step in (TraceStep("open_read", source), _write(source), move):
        cases += _pair("benign_" + step.op, "Preserved development directories", step,
                       [file, source], [dst], _layer(4, allowed, ("ws", allowed)),
                       _layer(4, allowed, (src, allowed), (dst, allowed)))
    return cases


def build_linux_stage2_bundle() -> list[OracleCase]:
    """Return 16 before/after pairs for each Linux backend in stable order."""
    return _bwrap() + _landlock()
