"""Finite prepared mount views. Setup is evaluated in AST order, once."""

from __future__ import annotations

from dataclasses import dataclass, replace
from posixpath import dirname, join, normpath

import z3

from sandbox_verify.extractors.ast_types import ParsedBwrapProfile
from sandbox_verify.harden.diagnostics import absolute, covers
from .model import (
    ABSENT, DIR, FILE, SYM, Op, Policy, Request, SymbolicFsSpec, Tree, Unsupported,
    member, select, verify,
)


@dataclass(frozen=True)
class _Mount:
    identity: int
    source: str | None
    readonly: bool


class BwrapPolicy(Policy):
    backend = "bwrap"

    def __init__(self, profile: ParsedBwrapProfile, spec: SymbolicFsSpec):
        super().__init__(Tree(spec))
        if profile.flags.args_fds:
            raise Unsupported("Unexpanded argument descriptors")
        fs = self.tree
        source_kinds = dict(zip(fs.names, fs.kinds))
        mounts: dict[str, _Mount] = {}
        links: dict[str, str] = {}
        directories = set()
        for index, m in enumerate(sorted(profile.mounts, key=lambda m: m.order)):
            path = absolute(m.dest)
            op = m.op.removesuffix("-try")
            if op == "--remount-ro":
                if path not in mounts:
                    raise Unsupported("Missing mount for remount")
                mounts[path] = replace(mounts[path], readonly=True)
                continue
            if op == "--dir":
                directories.add(path)
                continue
            if op == "--symlink":
                if not m.src or path in mounts:
                    raise Unsupported("Invalid setup symlink")
                links[path] = normpath(join(dirname(path), m.src))
                continue
            if op == "--tmpfs":
                source = None
            elif op in ("--bind", "--dev-bind", "--ro-bind"):
                if not m.src:
                    raise Unsupported("Missing bind source")
                source = absolute(m.src)
                kind = source_kinds.get(source, ABSENT)
                if kind == ABSENT and m.is_try:
                    continue
                if kind not in (FILE, DIR):
                    raise Unsupported("Missing or unresolved mandatory bind source")
            else:
                raise Unsupported(f"Unsupported mount operation {m.op}")
            # A new parent hides even a longer previously installed prefix.
            mounts = {p: v for p, v in mounts.items() if not covers(path, p)}
            links = {p: v for p, v in links.items() if not covers(path, p)}
            directories = {p for p in directories if not covers(path, p)}
            mounts[path] = _Mount(index, source, m.is_readonly)

        def resolve(name):
            seen = set()
            while True:
                prefix = next((p for p in links if covers(p, name)), None)
                if prefix is None:
                    return name
                if prefix in seen:
                    raise Unsupported("Cyclic setup symlink")
                seen.add(prefix)
                name = _rebase(links[prefix], prefix, name)

        roots, visible, writable, host, kinds, mount_ids = [], [], [], [], [], []
        for i, name in enumerate(fs.names):
            dest = resolve(name)
            root = max((p for p in mounts if covers(p, dest)), key=len, default=None)
            mount = mounts.get(root)
            backing = None
            kind = ABSENT
            if mount:
                visible.append(i)
                if not mount.readonly:
                    writable.append(i)
                if root == dest:
                    roots.append(i)
                if mount.source is None:
                    kind = DIR if root == dest else ABSENT
                else:
                    backing = _rebase(mount.source, root, dest)
                    kind = source_kinds.get(backing, ABSENT)
                    if kind == SYM:
                        raise Unsupported("Missing link text in bind source")
            if dest in directories:
                if kind not in (ABSENT, DIR):
                    raise Unsupported("Directory setup conflicts with a non-directory")
                if kind == ABSENT and backing is not None:
                    raise Unsupported("Host setup mutation is outside this fragment")
                kind = DIR
                if not mount:
                    visible.append(i)
            host.append(fs.ids.get(backing, -1))
            kinds.append(kind)
            mount_ids.append(mount.identity if mount else -1)
        self.host_ids = tuple(host)
        self.set_view(kinds)
        self.mount_ids = tuple(mount_ids)
        self.roots = tuple(roots)
        self.visible = tuple(visible)
        self.writable = tuple(writable)

    def permits(self, r: Request):
        write = member(r.src, self.writable)
        removable = z3.And(write, z3.Not(member(r.src, self.roots)))
        return z3.Or(
            r.op == Op.NOOP,
            z3.And(r.op == Op.OPEN_READ, member(r.src, self.visible)),
            z3.And(z3.Or(r.op == Op.OPEN_WRITE, r.creation), write),
            z3.And(r.op == Op.UNLINK, removable),
            z3.And(r.transfer, removable, member(r.dst, self.writable),
                   select(r.src, self.mount_ids) == select(r.dst, self.mount_ids)),
        )


def _rebase(base, prefix, name):
    return normpath(join(base, name[len(prefix):].lstrip("/")))


def verify_bwrap_p1(profile: ParsedBwrapProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(BwrapPolicy, profile, fs_spec, "P1", max_k)


def verify_bwrap_p3(profile: ParsedBwrapProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(BwrapPolicy, profile, fs_spec, "P3", max_k)


def verify_bwrap_non_vacuity(profile: ParsedBwrapProfile, fs_spec: SymbolicFsSpec):
    return verify(BwrapPolicy, profile, fs_spec, "NON_VACUITY", 1)
