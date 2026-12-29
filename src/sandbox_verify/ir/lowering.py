"""Checked translation of extractor ASTs into the static filesystem IR.

Only COMPLETE results expose a unified verifier input. A partial backend profile
is for inspection only. Equivalence means agreement on the synthesized finite set
of probes, without any claim about installation or kernel behavior.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import re
from typing import Any, Iterable, Literal

from sandbox_verify.extractors import ast_types as ast

from . import (
    AccessRequest, AnyFilter, BwrapMount, BwrapProfile, FcntlCommandFilter,
    Filter, LandlockProfile, LandlockRule, LiteralFilter, RegexFilter,
    RequireAll, RequireAny, RequireNot, SBPLProfile, SBPLRule, SubpathFilter,
    UnifiedSandboxIR, VnodeTypeFilter, normalize_path, path_ancestors,
)
from .sbpl import OPERATION_PARENT

Profile = SBPLProfile | BwrapProfile | LandlockProfile
Status = Literal["COMPLETE", "PARTIAL_UNKNOWN", "REJECTED"]


class _Record:
    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]):
        return cls(**data)

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True)

    @classmethod
    def from_json(cls, text: str):
        return cls.from_dict(json.loads(text))


@dataclass(frozen=True)
class UnsupportedConstruct(_Record):
    backend: str
    location: str
    kind: str
    raw: str
    reason: str


@dataclass(frozen=True)
class TranslationProbe(_Record):
    path: str
    operation: str
    ast_decision: str
    ir_decision: str
    matched: bool


@dataclass(frozen=True)
class TranslationValidationReport(_Record):
    probe_count: int
    matched_count: int
    mismatches: tuple[TranslationProbe, ...]
    equivalent: bool

    def __post_init__(self) -> None:
        if (self.matched_count < 0
                or self.matched_count + len(self.mismatches) != self.probe_count
                or self.equivalent != (self.probe_count > 0 and not self.mismatches)
                or any(p.matched or p.ast_decision == p.ir_decision for p in self.mismatches)):
            raise ValueError("Inconsistent translation validation report")

    def to_dict(self) -> dict[str, Any]:
        return {
            "probe_count": self.probe_count, "matched_count": self.matched_count,
            "mismatches": [p.to_dict() for p in self.mismatches],
            "equivalent": self.equivalent,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> TranslationValidationReport:
        return cls(data["probe_count"], data["matched_count"],
                   tuple(TranslationProbe.from_dict(p) for p in data["mismatches"]),
                   data["equivalent"])


@dataclass(frozen=True)
class LoweringResult(_Record):
    backend: str
    status: Status
    ir_profile: Profile | None
    unified_ir: UnifiedSandboxIR | None
    unsupported_constructs: tuple[UnsupportedConstruct, ...]
    validation: TranslationValidationReport | None
    provenance: dict[str, Any]

    def __post_init__(self) -> None:
        if self.status == "COMPLETE":
            if (self.unsupported_constructs or not self.validation
                    or not self.validation.equivalent or self.unified_ir is None
                    or self.unified_ir.backend != self.backend
                    or self.unified_ir.profile != self.ir_profile):
                raise ValueError("COMPLETE requires a validated unified profile")
        elif self.unified_ir is not None or self.status not in ("PARTIAL_UNKNOWN", "REJECTED"):
            raise ValueError("Invalid status for unified profile")

    def to_dict(self) -> dict[str, Any]:
        return {
            "backend": self.backend, "status": self.status,
            "ir_profile": self.ir_profile.to_dict() if self.ir_profile else None,
            "unified_ir": self.unified_ir.to_dict() if self.unified_ir else None,
            "unsupported_constructs": [u.to_dict() for u in self.unsupported_constructs],
            "validation": self.validation.to_dict() if self.validation else None,
            "provenance": self.provenance,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> LoweringResult:
        backend = data["backend"]
        unified = data["unified_ir"]
        profile = data["ir_profile"]
        if unified is not None:
            unified = UnifiedSandboxIR.from_dict(unified)
            if unified.backend != backend or unified.profile.to_dict() != profile:
                raise ValueError("inconsistent backend and unified profiles")
            profile = unified.profile
        elif profile is not None:
            typ = {"sbpl": SBPLProfile, "bwrap": BwrapProfile, "landlock": LandlockProfile}
            profile = typ[backend].from_dict(profile)
        if isinstance(profile, BwrapProfile):
            profile.mounts = tuple(_ProcMount.from_dict(m.to_dict()) if m.kind == "proc" else m
                                   for m in profile.mounts)
        report = data["validation"]
        return cls(backend, data["status"], profile, unified,
                   tuple(UnsupportedConstruct.from_dict(u) for u in data["unsupported_constructs"]),
                   TranslationValidationReport.from_dict(report) if report else None,
                   data["provenance"])


def _result(
    backend: str, profile: Profile | None, issues: list[UnsupportedConstruct],
    provenance: dict[str, Any], report: TranslationValidationReport | None = None,
) -> LoweringResult:
    unified = None
    status: Status
    if profile is None or (report is not None and not report.equivalent):
        status = "REJECTED"
    elif issues or report is None:
        status = "PARTIAL_UNKNOWN"
    else:
        status = "COMPLETE"
        unified = UnifiedSandboxIR(profile.name, backend, **{backend: profile},
                                   metadata={"lowering_status": status, **provenance})
    return LoweringResult(backend, status, profile, unified, tuple(issues), report, provenance)


class _Checks:
    """Stream successes and retain all concrete counterexamples."""

    def __init__(self) -> None:
        self.count = 0
        self.failures: list[TranslationProbe] = []

    def compare(self, path: str, operation: str, source: str, target: str) -> None:
        self.count += 1
        if source != target:
            self.failures.append(TranslationProbe(path, operation, source, target, False))

    def report(self) -> TranslationValidationReport:
        return TranslationValidationReport(
            self.count, self.count - len(self.failures), tuple(self.failures),
            self.count > 0 and not self.failures,
        )


def _decision(allowed: bool) -> str:
    return "allow" if allowed else "deny"


# The source interpreters below use only extractor types and local path
# operations. In particular they do not call IR matchers or lowering helpers.
def _path(path: str) -> str:
    return "/" + "/".join(part for part in path.split("/") if part)


def _parent(path: str) -> str:
    return path.rpartition("/")[0] or "/"


def _covers(root: str, path: str) -> bool:
    return root == "/" or path == root or path.startswith(root + "/")


def _valid_path(path: str) -> bool:
    return (path.startswith("/") and "\x00" not in path
            and not {".", ".."}.intersection(path.split("/")))


def _probes(anchors: Iterable[str], extra: Iterable[str]) -> list[str]:
    paths = {"/", *extra}
    for anchor in anchors:
        p = _path(anchor)
        paths.update((p, _parent(p), p.swapcase(), p.rstrip("/") + "/child",
                      p.rstrip("/") + "-sibling" if p != "/" else "/sibling"))
    absent = "/__absent__"
    while absent in paths:
        absent += "_"
    return sorted(paths | {absent})


# SBPL ---------------------------------------------------------------------

_VNODES = {
    "DIRECTORY": "DIRECTORY", "REGULAR-FILE": "REGULAR-FILE", "SYMLINK": "SYMLINK",
    "FILE": "REGULAR-FILE", "REGULAR": "REGULAR-FILE", "SYMBOLIC-LINK": "SYMLINK",
}
_PATH_FILTERS = {"literal", "path", "subpath", "path-ancestors", "param"}


def _alternatives(filters: list[Filter]) -> Filter:
    if not filters:
        return AnyFilter()
    return filters[0] if len(filters) == 1 else RequireAny(tuple(filters))


def _lower_filter(
    f: ast.SBPLFilter, loc: str, params: dict[str, str], issues: list[UnsupportedConstruct],
) -> Filter | None:
    def unsupported(reason: str, kind: str = f.kind) -> Filter | None:
        issues.append(UnsupportedConstruct(
            "sbpl", loc, kind, f.raw or json.dumps(f.to_dict()), reason,
        ))
        return None

    children = _lower_filters(f.children, loc + ".children", params, issues)
    if f.kind in ("require-any", "require-all", "require-not"):
        if (not f.children or (f.kind == "require-not" and len(f.children) != 1)
                or f.value is not None or f.values or f.param_name is not None):
            return unsupported("Invalid Boolean filter operands")
        if children is None:
            return None
        if f.kind == "require-not":
            return RequireNot(children[0])
        return (RequireAll if f.kind == "require-all" else RequireAny)(tuple(children))
    if f.children:
        return unsupported("Unexpected nested operands")
    if f.param_name is not None:
        # The extractor has a single binding slot. Mixed or repeated parameter
        # operands cannot be reconstructed from that slot alone.
        if f.value is None:
            return unsupported(f"Unresolved parameter {f.param_name}", "param")
        if (params.get(f.param_name, f.value) != f.value
                or (f.values and f.values != [f.value])
                or (f.raw and len(re.findall(r"\(param\s", f.raw)) > 1)):
            return unsupported("Ambiguous parameter operands", "param")
    values = f.values or ([] if f.value is None else [f.value])
    if not values or (f.value is not None and f.value != values[0]):
        return unsupported("Missing or inconsistent scalar operands")
    if f.kind in _PATH_FILTERS:
        if not all(_valid_path(v) for v in values):
            return unsupported("Expected absolute, resolved paths")
        if f.kind == "path-ancestors":
            return _alternatives([LiteralFilter(p) for v in values
                                  for p in path_ancestors(v, include_self=True)])
        predicate = SubpathFilter if f.kind == "subpath" else LiteralFilter
        return _alternatives([predicate(normalize_path(v)) for v in values])
    if f.kind == "regex":
        for pattern in values:
            try:
                re.compile(pattern)
            except (re.error, OverflowError, RecursionError) as exc:
                return unsupported(f"Invalid regular expression: {exc}")
        # The parser has already decoded the literal delimiter. No second
        # string unescaping is appropriate for the raw regex body.
        return _alternatives([RegexFilter(v) for v in values])
    if f.kind == "vnode-type":
        if not all(v in _VNODES for v in values):
            return unsupported("Unknown vnode type")
        return _alternatives([VnodeTypeFilter(_VNODES[v]) for v in values])
    if f.kind == "fcntl-command":
        if not all(re.fullmatch(r"[0-9]+", v) for v in values):
            return unsupported("Expected numeric command identifiers")
        try:
            return FcntlCommandFilter(tuple(map(int, values)))
        except ValueError:
            return unsupported("Command identifier out of range")
    return unsupported("Filter outside the filesystem model")


def _lower_filters(
    filters: list[ast.SBPLFilter], loc: str, params: dict[str, str],
    issues: list[UnsupportedConstruct],
) -> list[Filter] | None:
    """Visit all siblings for diagnostics, but never weaken a Boolean expression."""
    lowered = []
    for i, f in enumerate(filters):
        child = _lower_filter(f, f"{loc}[{i}]", params, issues)
        if child is not None:
            lowered.append(child)
    return lowered if len(lowered) == len(filters) else None


def lower_sbpl_validated(
    parsed: ast.ParsedSBPLProfile, *, canonical_case: bool = True,
    probe_paths: Iterable[str] = (),
) -> LoweringResult:
    """Use literal path operands and their ancestors as the case-preserving tree."""
    issues: list[UnsupportedConstruct] = []
    rules: list[SBPLRule] = []
    nodes: dict[str, str] = {}

    def unsupported(loc: str, kind: str, raw: str, reason: str) -> None:
        issues.append(UnsupportedConstruct("sbpl", loc, kind, raw, reason))

    if parsed.version not in (None, 1):
        unsupported("version", "version", str(parsed.version), "Unsupported language version")
    if parsed.default_action not in (None, "allow", "deny"):
        unsupported("default_action", "default", parsed.default_action, "Unknown fallback")
    for i, name in enumerate(parsed.imports):
        unsupported(f"imports[{i}]", "import", name, "Unexpanded import")
    for i, form in enumerate(parsed.extra_forms):
        unsupported(f"extra_forms[{i}]", "extra_form", form, "Uninterpreted top-level form")

    def emit(action: str, op: str, predicate: Filter, source: str) -> None:
        rules.append(SBPLRule(action, op, predicate, source))
        # The descriptor baseline is separate from the file* hierarchy.
        if op == "default" and action == "deny" and isinstance(predicate, AnyFilter):
            rules.append(SBPLRule("allow", "system-fcntl", FcntlCommandFilter((80, 110)),
                                  source + ":descriptor-baseline"))

    if not any("default" in r.operations for r in parsed.rules):
        emit(parsed.default_action or "deny", "default", AnyFilter(), "implicit")
    for i, rule in enumerate(parsed.rules):
        loc = f"rules[{i}]"
        raw = rule.raw or json.dumps(rule.to_dict())
        start = len(issues)
        if rule.condition is not None:
            unsupported(loc + ".condition", "if", rule.condition, "Conditional rule")
        if rule.action not in ("allow", "deny") or not rule.operations:
            unsupported(loc, "rule", raw, "Expected action and operations")
        for j, mod in enumerate(rule.modifiers):
            if mod.kind not in ("message", "no-report", "report"):
                unsupported(f"{loc}.modifiers[{j}]", mod.kind, mod.raw or mod.kind,
                            "Unknown decision modifier")
        parts = _lower_filters(rule.filters, loc + ".filters", parsed.params, issues)
        valid = len(issues) == start
        valid_ops: list[str] = []
        for j, op in enumerate(rule.operations):
            if op not in OPERATION_PARENT:
                unsupported(f"{loc}.operations[{j}]", "operation", op, "Unknown operation")
            elif valid and parts is not None:
                valid_ops.append(op)
        if valid_ops:
            predicate = _alternatives(parts)
            ordered_ops = [op for op in valid_ops if op == "default"] + [
                op for op in valid_ops if op != "default"
            ]
            for op in ordered_ops:
                emit(rule.action, op, predicate, loc)
        if canonical_case and valid:
            for f in rule.all_filters():
                if f.kind in _PATH_FILTERS:
                    for path in f.values or [f.value]:
                        for node in path_ancestors(path, include_self=True):
                            if nodes.setdefault(node.lower(), node) != node:
                                unsupported(loc, "canonical_case", path,
                                            "Conflicting canonical node spellings")

    profile = SBPLProfile(tuple(rules), canonical_case, tuple(nodes.values()), "sbpl-lowered")
    provenance = {"source_ids": [r.comment for r in rules], "params": dict(parsed.params),
                  "canonical_case": canonical_case, "case_source": "path operands"}
    report = None if issues else validate_sbpl_lowering(
        parsed, profile, canonical_case=canonical_case, probe_paths=probe_paths)
    return _result("sbpl", profile, issues, provenance, report)


def _ast_filter(f: ast.SBPLFilter, path: str, vnode: str, cmd: int | None) -> bool:
    if f.kind == "require-not":
        return not _ast_filter(f.children[0], path, vnode, cmd)
    if f.kind in ("require-any", "require-all"):
        combine = any if f.kind == "require-any" else all
        return combine(_ast_filter(c, path, vnode, cmd) for c in f.children)
    for value in f.values or [f.value]:
        if f.kind in ("literal", "path", "param"):
            matched = path == _path(value)
        elif f.kind == "subpath":
            matched = _covers(_path(value), path)
        elif f.kind == "path-ancestors":
            matched = _covers(path, _path(value))
        elif f.kind == "regex":
            matched = re.search(value, path) is not None
        elif f.kind == "vnode-type":
            aliases = {"REGULAR-FILE": ("REGULAR", "FILE"), "SYMLINK": ("SYMBOLIC-LINK",)}
            matched = vnode in ("ANY", value) or value in aliases.get(vnode, ())
        elif f.kind == "fcntl-command":
            matched = cmd == int(value)
        else:
            raise ValueError(f"Unsupported source filter: {f.kind}")
        if matched:
            return True
    return False


def _ast_sbpl(
    parsed: ast.ParsedSBPLProfile, path: str, op: str, vnode: str, cmd: int | None,
) -> str:
    # Search backward for a winner, using operation families directly.
    for rule in reversed(parsed.rules):
        if not any(key in ("default", op) or (key.endswith("*") and op.startswith(key[:-1]))
                   for key in rule.operations):
            continue
        if rule.filters and not any(_ast_filter(f, path, vnode, cmd) for f in rule.filters):
            continue
        if (
            "default" in rule.operations
            and "system-fcntl" not in rule.operations
            and not rule.filters
            and op == "system-fcntl"
            and cmd in (80, 110)
        ):
            return "allow"
        return rule.action
    if not any("default" in r.operations for r in parsed.rules):
        if cmd in (80, 110):
            return "allow"
        return parsed.default_action or "deny"
    return "deny"


def _ast_canonical(path: str, nodes: dict[str, str]) -> str:
    path = candidate = _path(path)
    while candidate != "/":
        if candidate.lower() in nodes:
            return nodes[candidate.lower()] + path[len(candidate):]
        candidate = _parent(candidate)
    return path


def _regex_sample(pattern: str) -> str:
    """Seed probes for simple path patterns, including escaped punctuation."""
    sample = re.sub(r"\\([^\w])", r"\1", pattern.removeprefix("^").removesuffix("$"))
    return "/" + sample.lstrip("/")


def validate_sbpl_lowering(
    parsed: ast.ParsedSBPLProfile, ir_profile: SBPLProfile, *, canonical_case: bool = True,
    probe_paths: Iterable[str] = (),
) -> TranslationValidationReport:
    """Check supported rules on concrete operations, vnode types and command IDs."""
    anchors: set[str] = set()
    commands = {3, 80, 110}
    nodes: dict[str, str] = {}
    for rule in parsed.rules:
        for f in rule.all_filters():
            for value in f.values or [f.value]:
                if f.kind in ("literal", "path", "param", "subpath", "path-ancestors"):
                    prefix = _path(value)
                    anchors.add(prefix)
                    while canonical_case and prefix != "/":
                        nodes.setdefault(prefix.lower(), prefix)
                        prefix = _parent(prefix)
                elif f.kind == "regex":
                    anchors.add(_regex_sample(value))
                elif f.kind == "fcntl-command":
                    commands.add(int(value))

    operations = ("file*", "file-read*", "file-write*", "file-read-data",
                  "file-read-metadata", "file-write-data", "file-write-create",
                  "file-write-unlink", "file-write-mode", "system-fcntl")
    checks = _Checks()
    for path in _probes(anchors, probe_paths):
        canonical = _ast_canonical(path, nodes)
        for op in operations:
            for cmd in ([None, *sorted(commands)] if op == "system-fcntl" else [None]):
                for vnode in ("ANY", "DIRECTORY", "REGULAR-FILE", "SYMLINK"):
                    source = _ast_sbpl(parsed, canonical, op, vnode, cmd)
                    request = AccessRequest(path, op, vnode, cmd)
                    target = _decision(ir_profile.permits(request))
                    label = op if cmd is None else f"{op}({cmd})"
                    if vnode != "ANY":
                        label += f"[{vnode}]"
                    checks.compare(path, label, source, target)
    return checks.report()


# bwrap --------------------------------------------------------------------

_BINDS = {"--ro-bind", "--bind", "--dev-bind", "--ro-bind-try", "--bind-try"}
_MOUNTS = _BINDS | {"--tmpfs", "--remount-ro", "--symlink", "--dev", "--dir", "--proc"}


class _ProcMount(BwrapMount):
    """Preserve the unary form omitted from the shared IR's argv renderer."""

    def to_argv(self) -> list[str]:
        return ["--proc", self.dest]


def lower_bwrap_validated(
    parsed: ast.ParsedBwrapProfile, *, setup_existing_paths: set[str] | None = None,
    probe_paths: Iterable[str] = (),
) -> LoweringResult:
    """Translate ordered mount decisions, excluding process and descriptor semantics."""
    issues: list[UnsupportedConstruct] = []
    mounts: list[BwrapMount] = []
    existing = (None if setup_existing_paths is None
                else {normalize_path(p) for p in setup_existing_paths})
    aborted = False

    def unsupported(loc: str, kind: str, raw: str, reason: str) -> None:
        issues.append(UnsupportedConstruct("bwrap", loc, kind, raw, reason))

    for loc, flags in (("unknown_flags", getattr(parsed, "unknown_flags", ())),
                       ("flags.extra_flags", parsed.flags.extra_flags),
                       ("flags.args_fds", parsed.flags.args_fds)):
        for i, item in enumerate(flags):
            flag = item[0] if isinstance(item, (tuple, list)) else item
            unsupported(f"{loc}[{i}]", "--args" if loc == "flags.args_fds" else flag,
                        json.dumps(item), "Unknown flag or unexpanded arguments")

    for i, m in enumerate(parsed.mounts):
        loc = f"mounts[{i}]"
        raw = json.dumps(m.to_dict())
        if m.perms is not None:
            unsupported(loc + ".perms", "--perms", m.perms, "Mode restrictions not modeled")
        if m.size is not None:
            unsupported(loc + ".size", "--size", str(m.size), "Capacity not modeled")
        if m.op not in _MOUNTS:
            unsupported(loc, m.op, raw, "Unsupported mount kind")
            continue
        if not _valid_path(m.dest):
            unsupported(loc, m.op, raw, "Unresolved destination")
            continue
        source = target = None
        exists = True
        if m.op in _BINDS:
            if not m.src or not _valid_path(m.src):
                unsupported(loc, m.op, raw, "Unresolved bind source")
                continue
            source = normalize_path(m.src)
            exists = existing is None or source in existing
            if not exists and not m.is_try:
                unsupported(loc, m.op, raw, "Required source missing at setup")
                aborted = True
        elif m.op == "--symlink":
            if not m.src:
                unsupported(loc, m.op, raw, "Missing symlink target")
                continue
            target = m.src
        elif m.src is not None:
            unsupported(loc, m.op, raw, "Unexpected source operand")
            continue
        mount_type = _ProcMount if m.op == "--proc" else BwrapMount
        mounts.append(mount_type(m.op[2:], normalize_path(m.dest), source, exists, target, loc))

    provenance = {
        "scope": "mount visibility and writability",
        "source_ids": [m.origin for m in mounts],
        "setup_existing_paths": sorted(existing) if existing is not None else None,
        "uninterpreted_flags": [k for k, v in parsed.flags.to_dict().items() if v],
    }
    if any(m.kind == "proc" for m in mounts):
        # The static mount model has no per-entry procfs rights.
        provenance["proc"] = "visible mount without a general write grant"
    profile = BwrapProfile(tuple(mounts), name="bwrap-lowered")
    report = None if issues else validate_bwrap_lowering(
        parsed, profile, setup_existing_paths=setup_existing_paths, probe_paths=probe_paths)
    return _result("bwrap", None if aborted else profile, issues, provenance, report)


def _ast_mount(
    installed: list[ast.BwrapMountOp], path: str,
) -> tuple[str | None, bool]:
    """Fold a single lookup through the source word without building a VFS."""
    owner, writable = None, False
    for m in installed:
        dest = _path(m.dest)
        if not _covers(dest, path):
            continue
        # A remount reflags only its own mount. An overmount replaces
        # everything previously visible beneath its destination.
        if m.op == "--remount-ro" and owner and owner != dest and _covers(dest, owner):
            continue
        owner = dest
        writable = m.op in ("--bind", "--bind-try", "--dev-bind", "--dir", "--dev", "--tmpfs")
    return owner, writable


def validate_bwrap_lowering(
    parsed: ast.ParsedBwrapProfile, ir_profile: BwrapProfile, *,
    setup_existing_paths: set[str] | None = None, probe_paths: Iterable[str] = (),
) -> TranslationValidationReport:
    existing = None if setup_existing_paths is None else {_path(p) for p in setup_existing_paths}
    installed = []
    anchors = set()
    aborted = False
    for m in parsed.mounts:
        anchors.add(m.dest)
        if m.src and m.src.startswith("/"):
            anchors.add(m.src)
        if "bind" in m.op and existing is not None and _path(m.src) not in existing:
            if not m.op.endswith("-try"):
                aborted = True
            continue
        installed.append(m)
    try:
        ir_profile.installed_mounts()
        ir_aborted = False
    except ValueError:
        ir_aborted = True

    checks = _Checks()
    for path in _probes(anchors, probe_paths):
        p = _path(path)
        owner, writable = _ast_mount(installed, p)
        _, parent_writable = _ast_mount(installed, _parent(p))
        for op, granted in (("read", owner is not None), ("write", writable),
                            ("create", parent_writable), ("unlink", parent_writable and owner != p)):
            source = "abort" if aborted else _decision(granted)
            target = "abort" if ir_aborted else _decision(ir_profile.permits(path, op))
            checks.compare(path, op, source, target)
    return checks.report()


# Landlock -----------------------------------------------------------------


def lower_landlock_validated(
    extracted: ast.ExtractedLandlockProfile, *, probe_paths: Iterable[str] = (),
) -> LoweringResult:
    """Translate a prepared, single-layer PATH_BENEATH ruleset or explicit no-layer outcome."""
    issues: list[UnsupportedConstruct] = []
    abi = extracted.abi_version
    applied = getattr(extracted, "ruleset_applied", extracted.enforced)
    handled = int(extracted.handled_access_fs)
    rules: list[LandlockRule] = []
    provenance = {
        "ruleset_applied": applied, "compatibility": extracted.compatibility,
        "handled_access_fs": handled, "rules": [r.to_dict() for r in extracted.rules],
        "skipped_paths": [s.to_dict() for s in extracted.skipped_paths],
    }

    def unsupported(loc: str, kind: str, raw: str, reason: str) -> None:
        issues.append(UnsupportedConstruct("landlock", loc, kind, raw, reason))

    valid_abi = type(abi) is int and abi in range(1, 6)
    if not valid_abi:
        unsupported("abi_version", "abi", str(abi), "Expected integer ABI 1 through 5")
    if extracted.fatal_error is not None:
        unsupported("fatal_error", "preparation", extracted.fatal_error, "Preparation failed")
    if extracted.compatibility not in ("best_effort", "hard_requirement"):
        unsupported("compatibility", "compatibility", extracted.compatibility,
                    "Unknown compatibility mode")
    # Some producers retain an installation outcome in addition to the
    # extractor's enforced/fatal_error pair. Never infer success from the ABI.
    for field in ("status", "enforcement_status", "ruleset_status"):
        status = getattr(extracted, field, None)
        if status is not None:
            known = ("enforced", "fully_enforced", "applied") if applied else ("ok(none)", "none")
            if str(status).lower() not in known:
                unsupported(field, "status", str(status), "Unconfirmed enforcement outcome")
    if applied is not True and applied is not False:
        unsupported("ruleset_applied", "status", str(applied), "Unknown installation state")
    if getattr(extracted, "degraded", False) or (applied and not extracted.enforced):
        unsupported("enforced", "status", str(extracted.enforced), "Degraded enforcement")
    if getattr(extracted, "unavailable", False):
        unsupported("unavailable", "status", "True", "Enforcement unavailable")
    if not applied and extracted.rules and not hasattr(extracted, "ruleset_applied"):
        unsupported("enforced", "status", str(extracted.enforced),
                    "Nonempty preparation without an explicit no-layer outcome")

    supported = int(ast.AccessFs.from_all(abi)) if valid_abi else None
    file_rights = int(ast.AccessFs.from_file(abi)) if valid_abi else None
    if isinstance(extracted.handled_access_fs, bool):
        unsupported("handled_access_fs", "access_mask", str(extracted.handled_access_fs),
                    "Expected integer access mask")
    elif applied is True and handled == 0:
        unsupported("handled_access_fs", "access_mask", str(handled),
                    "Enforced ruleset requires nonempty handled_access_fs")
    elif handled < 0 or (supported is not None and handled & ~supported):
        unsupported("handled_access_fs", "access_mask", str(handled), "Rights outside the ABI")
    for i, rule in enumerate(extracted.rules):
        loc = f"rules[{i}]"
        if rule.rule_type not in ("PathBeneath", "PATH_BENEATH", "LANDLOCK_RULE_PATH_BENEATH"):
            unsupported(loc, rule.rule_type, json.dumps(rule.to_dict()), "Unknown rule type")
            continue
        if not _valid_path(rule.resolved_path):
            unsupported(loc, "path", rule.resolved_path, "Unresolved object path")
            continue
        if isinstance(rule.access_mask, bool):
            unsupported(loc, "access_mask", str(rule.access_mask), "Expected integer access mask")
        elif rule.access_mask == 0:
            unsupported(loc, "access_mask", str(rule.access_mask), "Empty rule access mask")
        elif rule.access_mask < 0 or (supported is not None and rule.access_mask & ~supported):
            unsupported(loc, "access_mask", str(rule.access_mask), "Grant outside the ABI")
        elif applied is True and rule.access_mask & ~handled:
            unsupported(loc, "access_mask", str(rule.access_mask),
                        "Grant outside handled_access_fs")
        elif (
            file_rights is not None
            and rule.target_kind != "directory"
            and rule.access_mask & ~file_rights
        ):
            unsupported(loc, "access_mask", str(rule.access_mask),
                        "Directory-only rights on non-directory target")
        exists = getattr(rule, "exists_at_setup", True)
        if not isinstance(exists, bool):
            unsupported(loc, "exists_at_setup", str(exists), "Unknown setup state")
        if applied:
            rules.append(LandlockRule(normalize_path(rule.resolved_path), int(rule.access_mask),
                                      exists, loc))
    for i, skipped in enumerate(extracted.skipped_paths):
        loc = f"skipped_paths[{i}]"
        if skipped.fatal:
            unsupported(loc, "preparation", skipped.reason, "Fatal path preparation failure")
        if not _valid_path(skipped.configured_path):
            unsupported(loc, "path", skipped.configured_path, "Unresolved skipped path")
            continue
        if applied:
            rules.append(LandlockRule(normalize_path(skipped.configured_path), 0, False, loc))
    if issues:
        return _result("landlock", None, issues, provenance)

    profile = LandlockProfile(
        abi_version=abi, handled_access_fs=handled if applied else 0, rules=tuple(rules),
        unhandled_refer_mode="exdev" if applied else "unrestricted",
        name="landlock-lowered", notes="" if applied else "ruleset_applied=False (Ok(None))",
    )
    provenance["source_ids"] = [r.origin for r in rules]
    report = validate_landlock_lowering(extracted, profile, probe_paths=probe_paths)
    return _result("landlock", profile, issues, provenance, report)


def _ast_mask(extracted: ast.ExtractedLandlockProfile, path: str) -> int:
    mask = 0
    for rule in extracted.rules:
        if (getattr(rule, "exists_at_setup", True)
                and _covers(_path(rule.resolved_path), _path(path))):
            mask |= int(rule.access_mask)
    return mask


def validate_landlock_lowering(
    extracted: ast.ExtractedLandlockProfile, ir_profile: LandlockProfile, *,
    probe_paths: Iterable[str] = (),
) -> TranslationValidationReport:
    """Compare raw grants, handled decisions, and both directions of parent transitions."""
    applied = getattr(extracted, "ruleset_applied", extracted.enforced)
    handled = int(extracted.handled_access_fs) if applied else 0
    anchors = {s.configured_path for s in extracted.skipped_paths}
    for rule in extracted.rules:
        anchors.update((rule.configured_path, rule.resolved_path))
    refer = int(ast.AccessFs.REFER)
    checks = _Checks()
    for path in _probes(anchors, probe_paths):
        mask = _ast_mask(extracted, path) if applied else 0
        checks.compare(path, "effective_mask", hex(mask), hex(ir_profile.effective_mask(path)))
        for right in ast.AccessFs:
            bit = int(right)
            if applied and bit == refer:
                allowed = bool(handled & mask & refer)
            else:
                allowed = not (handled & bit) or bool(mask & bit)
            checks.compare(path, right.name, _decision(allowed),
                           _decision(ir_profile.permits(path, bit)))
        parent = _parent(_path(path))
        parent_mask = _ast_mask(extracted, parent) if applied else 0
        for src, dst, before, after in ((parent, path, parent_mask, mask),
                                        (path, parent, mask, parent_mask)):
            allowed = (not applied or _path(src) == _path(dst)
                       or (bool(before & after & refer & handled) and not (after & handled & ~before)))
            checks.compare(src, f"REFER->{dst}", _decision(allowed),
                           _decision(ir_profile.refer_rename_allowed(src, dst)[0]))
    return checks.report()


def lower_unified_validated(
    parsed: ast.ParsedSBPLProfile | ast.ParsedBwrapProfile | ast.ExtractedLandlockProfile,
    **kwargs: Any,
) -> LoweringResult:
    if isinstance(parsed, ast.ParsedSBPLProfile):
        return lower_sbpl_validated(parsed, **kwargs)
    if isinstance(parsed, ast.ParsedBwrapProfile):
        return lower_bwrap_validated(parsed, **kwargs)
    if isinstance(parsed, ast.ExtractedLandlockProfile):
        return lower_landlock_validated(parsed, **kwargs)
    raise TypeError(f"Unsupported extractor AST: {type(parsed).__name__}")
