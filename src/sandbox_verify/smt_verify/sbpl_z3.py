"""Last-match semantics for the typed, resolved SBPL filter fragment."""

from __future__ import annotations

import re

import z3

from sandbox_verify.extractors.ast_types import ParsedSBPLProfile, SBPLFilter
from sandbox_verify.harden.diagnostics import covers
from .model import (
    DIR, FILE, SYM, Op, Policy, Request, SymbolicFsSpec, Tree, Unsupported,
    member, verify,
)

_VNODES = {"DIRECTORY": DIR, "REGULAR-FILE": FILE, "REGULAR": FILE,
           "FILE": FILE, "SYMLINK": SYM, "SYMBOLIC-LINK": SYM}


def _operations(operation):
    if operation.startswith("file-"):
        return {operation, operation.rsplit("-", 1)[0] + "*", "file*", "default"}
    return {operation, "default"}


class SBPLPolicy(Policy):
    backend = "sbpl"

    def __init__(self, profile: ParsedSBPLProfile, spec: SymbolicFsSpec):
        super().__init__(Tree(spec, folded=True))
        if profile.imports or profile.extra_forms:
            raise Unsupported("Unresolved SBPL preamble")
        if profile.default_action not in ("allow", "deny", None):
            raise Unsupported("Unknown default action")
        self.default = profile.default_action == "allow"
        self.params = profile.params
        self.rules = []
        for rule in sorted(profile.rules, key=lambda rule: rule.order):
            if rule.condition is not None or rule.action not in ("allow", "deny"):
                raise Unsupported("Unresolved SBPL decision")
            filters = tuple(self._filter(f) for f in rule.filters)
            self.rules.append((set(rule.operations), filters, rule.action == "allow"))

    def _filter(self, f: SBPLFilter):
        """Precompute string predicates on the complete finite name alphabet."""
        if f.kind in ("require-all", "require-any", "require-not"):
            children = [self._filter(child) for child in f.children]
            if f.kind == "require-not":
                if len(children) != 1:
                    raise Unsupported("require-not needs one operand")
                return lambda i, k, c: z3.Not(children[0](i, k, c))
            join = z3.And if f.kind == "require-all" else z3.Or
            return lambda i, k, c: join([fn(i, k, c) for fn in children])
        values = f.values or ([f.value] if f.value is not None else [])
        if f.param_name is not None:
            if f.param_name not in self.params:
                raise Unsupported("Unresolved SBPL parameter")
            values = [self.params[f.param_name]]
        if not values:
            raise Unsupported(f"Missing {f.kind} operand")
        if f.kind == "vnode-type":
            if any(v not in _VNODES for v in values):
                raise Unsupported("Unknown vnode type")
            types = tuple(_VNODES[v] for v in values)
            return lambda i, k, c: member(k, types)
        if f.kind == "fcntl-command":
            try:
                commands = tuple(map(int, values))
            except ValueError as exc:
                raise Unsupported("Non-integer command") from exc
            return lambda i, k, c: member(c, commands)
        if f.kind in ("path", "literal"):
            matches = lambda p: p in values
        elif f.kind == "subpath":
            matches = lambda p: any(covers(base, p) for base in values)
        elif f.kind == "regex":
            try:
                patterns = [re.compile(v) for v in values]
            except re.error as exc:
                raise Unsupported("Invalid regex") from exc
            matches = lambda p: any(rx.search(p) for rx in patterns)
        else:
            raise Unsupported(f"Unsupported SBPL filter {f.kind}")
        accepted = tuple(i for i, p in enumerate(self.tree.names) if matches(p))
        return lambda i, k, c: member(i, accepted)

    def decision(self, operation, index, kind, command=-1):
        lattice = _operations(operation)
        result = z3.BoolVal(self.default)
        for ops, predicates, grant in self.rules:
            if ops.isdisjoint(lattice):
                continue
            match = z3.Or([f(index, kind, command) for f in predicates]) if predicates else True
            result = z3.If(match, grant, result)
        return result

    def permits(self, r: Request):
        def allows(name):
            return self.decision(name, r.src, r.kind)

        remove = allows("file-write-unlink")
        return z3.Or(
            r.op == Op.NOOP,
            z3.And(r.op == Op.OPEN_READ, allows("file-read-data")),
            z3.And(r.op == Op.OPEN_WRITE, allows("file-write-data")),
            z3.And(r.creation, self.decision("file-write-create", r.src, r.created_kind)),
            z3.And(r.op == Op.UNLINK, remove),
            z3.And(r.transfer, z3.Or(r.op == Op.LINK, remove),
                   self.decision("file-write-create", r.dst, r.kind)),
            z3.And(r.op == Op.FCNTL_OP, allows("file-read-data"),
                   self.decision("system-fcntl", r.src, r.kind, r.command)),
        )


def verify_sbpl_p1(profile: ParsedSBPLProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(SBPLPolicy, profile, fs_spec, "P1", max_k)


def verify_sbpl_p3(profile: ParsedSBPLProfile, fs_spec: SymbolicFsSpec, max_k=4):
    return verify(SBPLPolicy, profile, fs_spec, "P3", max_k)


def verify_sbpl_non_vacuity(profile: ParsedSBPLProfile, fs_spec: SymbolicFsSpec):
    return verify(SBPLPolicy, profile, fs_spec, "NON_VACUITY", 1)
