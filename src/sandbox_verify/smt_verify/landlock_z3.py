"""A single prepared PathBeneath layer over setup inode identities."""

from __future__ import annotations

import z3

from sandbox_verify.extractors.ast_types import AccessFs as A, ExtractedLandlockProfile
from sandbox_verify.harden.diagnostics import absolute
from .model import (
    ABSENT, DIR, FILE, Op, Policy, Request, SymbolicFsSpec, Tree, Unsupported,
    select, verify,
)


def _bits(mask):
    return z3.BitVecVal(int(mask), 16)


def _make(kind):
    return z3.If(kind == DIR, _bits(A.MAKE_DIR),
                 z3.If(kind == FILE, _bits(A.MAKE_REG), _bits(A.MAKE_SYM)))


class LandlockPolicy(Policy):
    backend = "landlock"

    def __init__(self, profile: ExtractedLandlockProfile, spec: SymbolicFsSpec):
        super().__init__(Tree(spec))
        if not profile.enforced or profile.fatal_error or any(s.fatal for s in profile.skipped_paths):
            raise Unsupported("No prepared Landlock layer")
        if not 1 <= profile.abi_version <= 5:
            raise Unsupported("Unknown ABI")
        if profile.include_workdir and (
            not profile.workdir or not any(r.configured_path == profile.workdir
                                           for r in profile.rules)
        ):
            raise Unsupported("Unresolved workdir grant")
        if profile.handled_access_fs < 0 or any(r.access_mask < 0 for r in profile.rules):
            raise Unsupported("Invalid negative access mask")
        fs = self.tree
        abi = profile.abi_version
        supported = A.from_all(abi)
        handled = profile.handled_access & supported
        # Unhandled rights are ambient except REFER, matching the project's
        # single-layer convention. An old grant cannot activate a new bit.
        self.ambient = _bits(supported & ~handled & ~A.REFER)
        masks = [A.NONE for _ in fs.names]
        for rule in profile.rules:
            if rule.rule_type != "PathBeneath":
                raise Unsupported("Unsupported rule type")
            i = fs.ids.get(absolute(rule.resolved_path))
            if i is None or fs.kinds[i] == ABSENT:
                continue
            if rule.target_kind not in ("directory", "file") or (
                (fs.kinds[i] == DIR) != (rule.target_kind == "directory")
            ):
                raise Unsupported("Rule kind disagrees with setup object")
            applicable = supported if fs.kinds[i] == DIR else A.from_file(abi)
            masks[i] |= rule.access & handled & applicable
        self.attached = tuple(map(_bits, masks))
        # Parents precede children in lexicographic order. Only directories
        # propagate grants, and only the original object keeps its own mask.
        inherited = []
        for i, p in enumerate(fs.names):
            parent = fs.parents[i]
            inherited.append(self.ambient if p == "/" else
                             z3.simplify(inherited[parent] | self.attached[parent]))
        self.inherited = tuple(inherited)

    def permits(self, r: Request):
        fs = self.tree
        parent = select(r.src, self.inherited)
        dest_parent = select(r.dst, self.inherited)
        obj = parent | z3.If(r.original, select(r.src, self.attached), _bits(0))
        same_parent = select(r.src, fs.parents) == select(r.dst, fs.parents)
        move = z3.Or(same_parent, z3.And(
            (parent & dest_parent & _bits(A.REFER)) != 0,
            (dest_parent & ~parent) == 0,
        ))
        read = z3.If(r.kind == DIR, _bits(A.READ_DIR), _bits(A.READ_FILE))
        remove = z3.If(r.kind == DIR, _bits(A.REMOVE_DIR), _bits(A.REMOVE_FILE))
        return z3.Or(
            r.op == Op.NOOP,
            z3.And(r.op == Op.OPEN_READ, (obj & read) != 0),
            z3.And(r.op == Op.OPEN_WRITE, (obj & _bits(A.WRITE_FILE)) != 0),
            z3.And(r.creation, (parent & _make(r.created_kind)) != 0),
            z3.And(r.op == Op.UNLINK, (parent & remove) != 0),
            z3.And(r.transfer, move, (dest_parent & _make(r.kind)) != 0,
                   z3.Or(r.op == Op.LINK, (parent & remove) != 0)),
        )


def verify_landlock_p1(profile: ExtractedLandlockProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(LandlockPolicy, profile, fs_spec, "P1", max_k)


def verify_landlock_p3(profile: ExtractedLandlockProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(LandlockPolicy, profile, fs_spec, "P3", max_k)


def verify_landlock_non_vacuity(profile: ExtractedLandlockProfile, fs_spec: SymbolicFsSpec):
    return verify(LandlockPolicy, profile, fs_spec, "NON_VACUITY", 1)
