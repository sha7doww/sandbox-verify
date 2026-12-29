"""Stable, deny-last lowering for the extractor's declarative SBPL fragment."""

from __future__ import annotations

from collections import Counter
from dataclasses import replace
import re
from typing import Iterable

from sandbox_verify.extractors.ast_types import ParsedSBPLProfile, SBPLFilter, SBPLRule
from sandbox_verify.extractors.sbpl_parser import (
    SBPLParseError,
    SExprString,
    parse_sbpl,
    sexpr_to_str,
)

from .diagnostics import (
    HardeningConfig,
    HardeningDiagnostic,
    HardeningResult,
    PathLike,
    ProtectedPath,
    Selector,
    branches,
)

# Start only at a run boundary. Collapsing each maximal run in one substitution
# leaves no reducible suffix, even when several metacharacters are adjacent.
_DOUBLE_ESCAPED_REGEX_META = re.compile(r"(?<!\\)\\{2,}([.*+?^${}()|\[\]])")
# In macOS libsandbox #"..." raw regex literals, only \" is unescaped; an odd
# backslash run before '"' or at end-of-pattern cannot round-trip verbatim.
_UNREPRESENTABLE_RAW_REGEX = re.compile(r'(?<!\\)(?:\\\\)*\\(?:"|$)')


def _quote(text: str) -> str:
    return sexpr_to_str(SExprString(text, 0, 0))


def _regex(text: str) -> str:
    # macOS libsandbox #"..." raw regex literals unescape ONLY \", preserving
    # single and double backslashes verbatim for POSIX regex compilation.
    if _UNREPRESENTABLE_RAW_REGEX.search(text):
        raise SBPLParseError(
            f"Pattern cannot be represented as raw SBPL regex literal: {text!r}"
        )
    return '#"' + text.replace('"', '\\"') + '"'


def _filter(f: SBPLFilter) -> str:
    if f.kind == "regex" and f.is_regex_literal:
        if f.values:
            return f"(regex {' '.join(map(_regex, f.values))})"
        if f.value is not None:
            return f"(regex {_regex(f.value)})"
    if f.children and f.kind in ("require-any", "require-all", "require-not"):
        return "(" + f.kind + " " + " ".join(map(_filter, f.children)) + ")"
    if f.raw is not None:
        return f.raw  # preserves quoted symbols and mixed scalar/filter arguments
    if f.param_name is not None:
        value = "(param " + _quote(f.param_name) + ")"
    elif f.values:
        if f.kind in ("literal", "path", "subpath", "path-ancestors", "regex"):
            value = " ".join(map(_quote, f.values))
        else:
            value = " ".join(f.values)
    elif f.value is not None:
        value = f.value if f.kind == "vnode-type" else _quote(f.value)
    else:
        raise ValueError(f"Missing operand for {f.kind}")
    return f"({f.kind} {value})"


def _render_rule(rule: SBPLRule) -> str:
    items = [rule.action, *rule.operations, *map(_filter, rule.filters)]
    for mod in rule.modifiers:
        suffix = "" if mod.value is None else " " + _quote(mod.value)
        items.append(mod.raw or f"(with {mod.kind}{suffix})")
    text = "(" + " ".join(items) + ")"
    return f"(if {rule.condition} {text})" if rule.condition else text


def render_sbpl(profile: ParsedSBPLProfile) -> str:
    """Serialize the AST. The caller retains the external parameter bindings."""
    lines = [] if profile.version is None else [f"(version {profile.version})"]
    lines.extend(f"(import {_quote(name)})" for name in profile.imports)
    lines.extend(profile.extra_forms)
    lines.extend(map(_render_rule, profile.rules))
    return "".join(line + "\n" for line in lines)


def _repair_raw_regex_pattern(pattern: str) -> str | None:
    """Repair double-escaped regex metacharacters (e.g. ``\\\\.`` -> ``\\.``) in ``#\"...\"``."""
    repaired = _DOUBLE_ESCAPED_REGEX_META.sub(r"\\\1", pattern)
    if repaired == pattern:
        return None
    try:
        re.compile(repaired)
    except (re.error, OverflowError):
        return None
    return repaired


def _repair_positive_filter(f: SBPLFilter) -> tuple[SBPLFilter, bool]:
    """Repair double-escaped raw regexes only in positive (non-negated) filter positions."""
    if f.kind == "require-not":
        return f, False
    if f.children and f.kind in ("require-all", "require-any"):
        changed = False
        rebuilt: list[SBPLFilter] = []
        for child in f.children:
            updated, hit = _repair_positive_filter(child)
            rebuilt.append(updated)
            changed |= hit
        return (replace(f, children=rebuilt, raw=None), True) if changed else (f, False)
    if f.kind == "regex" and f.is_regex_literal:
        if f.values:
            changed = False
            rebuilt_vals: list[str] = []
            for val in f.values:
                fixed = _repair_raw_regex_pattern(val)
                if fixed is not None:
                    rebuilt_vals.append(fixed)
                    changed = True
                else:
                    rebuilt_vals.append(val)
            if changed:
                return replace(
                    f,
                    value=rebuilt_vals[0] if len(rebuilt_vals) == 1 else None,
                    values=rebuilt_vals,
                    raw=None,
                ), True
            return f, False
        if f.value is not None:
            fixed = _repair_raw_regex_pattern(f.value)
            if fixed is not None:
                return replace(f, value=fixed, raw=None), True
    return f, False


def _repaired_regex_denies(rules: Iterable[SBPLRule]):
    """Emit repaired single-backslash copies of double-escaped raw-regex deny rules.

    Retaining the original deny preserves strict monotonic tightening (zero new
    grants) while closing GEM-10-class double-escaping defects.
    """
    for rule in rules:
        if rule.action != "deny" or "default" in rule.operations:
            continue
        changed = False
        repaired_filters: list[SBPLFilter] = []
        for flt in rule.filters:
            updated, hit = _repair_positive_filter(flt)
            repaired_filters.append(updated)
            changed |= hit
        if not changed:
            continue
        repaired_rule = replace(rule, filters=repaired_filters, raw=None)
        repaired_text = _render_rule(repaired_rule)
        yield (
            "H-SBPL-6",
            repaired_text,
            {"original": _render_rule(rule), "repaired": repaired_text},
        )


def _guards(
    paths: Iterable[Selector],
    read_paths: Iterable[Selector],
    config: HardeningConfig,
):
    """Each distinct obligation has a stable source and transform identifier."""
    tagged: list[tuple[Selector, bool]] = [
        *((item, False) for item in paths),
        *((item, True) for item in read_paths),
    ]
    for item, deny_read in tagged:
        for branch in branches((item,)):
            origin = {"pattern": branch.origin, "path": branch.path}
            for path, regex in branch.prefixes[:-1]:
                if regex and not config.pin_glob_intermediates:
                    continue
                if "{" in branch.origin and not config.expand_brace_ancestors:
                    continue
                predicate = f"(regex {_regex(regex)})" if regex else f"(literal {_quote(path)})"
                guard = f"(require-all (vnode-type DIRECTORY) {predicate})"
                yield "H-SBPL-2", f"(deny file-write-unlink {guard})", origin
            if branch.regex:
                target = f"(regex {_regex(branch.regex)})"
            else:
                kind = "subpath" if branch.kind == "subpath" else "literal"
                target = f"({kind} {_quote(branch.path)})"
            if deny_read:
                yield "H-SBPL-3", f"(deny file-read* {target})", origin
            if config.guard_nonexistent_targets:
                ops = "file-write-create file-write-data file-write-unlink"
                yield "H-SBPL-3", f"(deny {ops} {target})", origin
            else:
                yield "H-SBPL-2", f"(deny file-write-data file-write-unlink {target})", origin
    commands = config.block_fcntl_commands
    if commands:
        if any(type(c) is not int or c < 0 for c in commands):
            raise ValueError("fcntl commands must be nonnegative integers")
        numbers = " ".join(map(str, sorted(set(commands))))
        yield "H-SBPL-4", f"(deny system-fcntl (fcntl-command {numbers}))", {}


def _lower(
    profile: ParsedSBPLProfile,
    paths: tuple[Selector, ...],
    read_paths: tuple[Selector, ...],
    config: HardeningConfig,
    diagnostics: list[HardeningDiagnostic],
    applied: list[str],
) -> ParsedSBPLProfile:
    rules = list(profile.rules)
    if config.enforce_deny_last:
        # Defaults are the fallback policy, never a final catch-all denial.
        def priority(rule):
            if "default" in rule.operations:
                return 0
            return 1 if rule.action == "allow" else 2

        rules.sort(key=priority)
        if rules != profile.rules:
            applied.append("H-SBPL-1")
            diagnostics.append(HardeningDiagnostic(
                "H-SBPL-1", "info", "N5", "Placed specific denials after grants."
            ))
    seen = {_render_rule(r) for r in rules}
    additions = []
    guards = list(_guards(paths, read_paths, config))
    # Glob translation can itself emit a run of escapes. Close those guards
    # under the same additive repair before checking the certificate.
    candidates = [text for _, text, _ in guards if _DOUBLE_ESCAPED_REGEX_META.search(text)]
    generated = parse_sbpl("\n".join(candidates), params=profile.params).rules if candidates else []
    for code, text, detail in (
        *_repaired_regex_denies(rules), *guards, *_repaired_regex_denies(generated),
    ):
        if text in seen:
            continue
        seen.add(text)
        additions.append(text)
        if code not in applied:
            applied.append(code)
        if code == "H-SBPL-2":
            invariant, message = "N2", "Pinned a protected path or directory prefix."
        elif code == "H-SBPL-3":
            invariant, message = "N4", "Guarded target access independently of existence."
        elif code == "H-SBPL-6":
            invariant, message = "N1", "Repaired double-escaped raw SBPL regex literal in deny rule."
        else:
            invariant, message = "N7", "Added unconditional descriptor command coverage."
        diagnostics.append(HardeningDiagnostic(code, "info", invariant, message, detail))
    extra = parse_sbpl("\n".join(additions), params=profile.params)
    return replace(profile, rules=rules + extra.rules)


def _signature(rule: SBPLRule) -> SBPLRule:
    """Compare parsed and directly constructed ASTs without source metadata."""
    def clean(f: SBPLFilter) -> SBPLFilter:
        return replace(f, raw=None, children=[clean(c) for c in f.children])

    return replace(rule, raw=None, line=None, order=0,
                   filters=[clean(f) for f in rule.filters],
                   modifiers=[replace(m, raw=None) for m in rule.modifiers])


def harden_sbpl(
    profile: ParsedSBPLProfile,
    protected_paths: Iterable[Selector] = (),
    *,
    protected_subpaths: Iterable[PathLike] = (),
    protected_patterns: Iterable[PathLike] = (),
    protected_read_paths: Iterable[Selector] = (),
    protected_read_patterns: Iterable[PathLike] = (),
    config: HardeningConfig = HardeningConfig(),
) -> HardeningResult:
    """Protect declared names symbolically, including names absent at setup."""
    paths = (
        *protected_paths,
        *(ProtectedPath(p, "subpath") for p in protected_subpaths),
        *(ProtectedPath(p, "glob") for p in protected_patterns),
    )
    read_paths = (
        *protected_read_paths,
        *(ProtectedPath(p, "glob") for p in protected_read_patterns),
    )
    diagnostics, applied = [], []
    if profile.extra_forms or profile.imports:
        diagnostics.append(HardeningDiagnostic(
            "OPAQUE_FORMS", "warning", "N1",
            "Imports and opaque forms are preserved as a preamble. Their effects require review."
        ))
    unbound = sorted({f.param_name for r in profile.rules for f in r.all_filters()
                      if f.param_name is not None and f.param_name not in profile.params})
    if unbound:
        diagnostics.append(HardeningDiagnostic(
            "UNBOUND_PARAMS", "error", "N1", "Parameter bindings are incomplete.",
            {"parameters": unbound},
        ))
    lowered = profile
    text = ""
    try:
        lowered = _lower(profile, paths, read_paths, config, diagnostics, applied)
        text = render_sbpl(lowered)
        parsed = parse_sbpl(text, params=profile.params)
        before = Counter(_render_rule(r) for r in profile.rules if r.action == "allow")
        after = Counter(_render_rule(r) for r in parsed.rules if r.action == "allow")
        if before != after or parsed.default_action != profile.default_action:
            failure = "SBPL normalization changed grants or fallback policy."
        elif (parsed.imports != profile.imports or parsed.version != profile.version
              or parsed.extra_forms != profile.extra_forms
              or list(map(_signature, parsed.rules)) != list(map(_signature, lowered.rules))):
            failure = "SBPL round trip changed the policy AST."
        elif render_sbpl(_lower(parsed, paths, read_paths, config, [], [])) != text:
            failure = "SBPL normalization did not reach a fixed point."
        else:
            applied.append("H-SBPL-5")
            return HardeningResult("sbpl", parsed, text, diagnostics, applied, True)
    except SBPLParseError as exc:
        diagnostics.append(HardeningDiagnostic(
            "H-SBPL-5", "error", "N1",
            f"SBPL round trip failed to parse: {exc}",
            {"error": str(exc)},
        ))
        return HardeningResult("sbpl", lowered, text, diagnostics, applied, False)
    diagnostics.append(HardeningDiagnostic("H-SBPL-5", "error", "N1", failure))
    return HardeningResult("sbpl", parsed, text, diagnostics, applied, False)
