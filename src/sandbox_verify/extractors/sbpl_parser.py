"""Full recursive-descent Scheme/SBPL lexer and parser for macOS Seatbelt profiles.

Handles real-world SBPL syntax emitted by macOS system policies, `openai/codex`,
`anthropics/sandbox-runtime`, and `google-gemini/gemini-cli`:
- `;` line comments
- escaped double-quoted strings `"..."` and regex literals `#"..."`
- `(version 1)`, `(import "...")`
- `(allow ...)` and `(deny ...)` with single or multiple operations
- `(require-all ...)`, `(require-any ...)`, `(require-not ...)`
- `(literal ...)`, `(subpath ...)`, `(path ...)`, `(path-ancestors ...)`, `(regex ...)`
- `(vnode-type ...)`, `(fcntl-command ...)`, `(ioctl-command ...)`, `(fsctl-command ...)`
- `(with ...)` modifiers (e.g. `(with message "...")`, `(with no-report)`)
- `(param "NAME")` substitution (for `sandbox-exec -DNAME=VALUE`)
- conditional forms such as `(if (defined? 'TIOCSTI) (deny ...))`
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Union

from sandbox_verify.extractors.ast_types import (
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLModifier,
    SBPLRule,
)


class SBPLParseError(ValueError):
    """Syntax error raised while lexing or parsing an SBPL profile."""

    def __init__(self, message: str, line: int = 1, col: int = 1) -> None:
        self.line = line
        self.col = col
        super().__init__(f"SBPL parse error at {line}:{col}: {message}")


# ---------------------------------------------------------------------------
# Lexer Tokens & Raw S-Expression Tree
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Token:
    kind: str  # "LPAREN" | "RPAREN" | "QUOTE" | "STRING" | "REGEX" | "ATOM"
    value: str
    line: int
    col: int


@dataclass(frozen=True)
class SExprAtom:
    value: str
    line: int
    col: int


@dataclass(frozen=True)
class SExprString:
    value: str
    line: int
    col: int


@dataclass(frozen=True)
class SExprRegex:
    pattern: str
    line: int
    col: int


@dataclass(frozen=True)
class SExprQuote:
    inner: SExpr
    line: int
    col: int


@dataclass(frozen=True)
class SExprList:
    items: tuple[SExpr, ...]
    line: int
    col: int


SExpr = Union[SExprAtom, SExprString, SExprRegex, SExprQuote, SExprList]


def _escape_sbpl_string(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def _escape_sbpl_regex(pattern: str) -> str:
    return pattern.replace('"', '\\"')


def sexpr_to_str(expr: SExpr) -> str:
    """Render an S-expression back into compact SBPL text."""
    if isinstance(expr, SExprAtom):
        return expr.value
    if isinstance(expr, SExprString):
        return f'"{_escape_sbpl_string(expr.value)}"'
    if isinstance(expr, SExprRegex):
        return f'#"{_escape_sbpl_regex(expr.pattern)}"'
    if isinstance(expr, SExprQuote):
        return f"'{sexpr_to_str(expr.inner)}"
    return "(" + " ".join(sexpr_to_str(item) for item in expr.items) + ")"


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------


_DELIMITERS = frozenset({"(", ")", ";", '"', "'"})


def tokenize_sbpl(text: str) -> list[Token]:
    """Tokenize an SBPL source string into a flat token stream."""
    tokens: list[Token] = []
    n = len(text)
    i = 0
    line = 1
    col = 1

    def read_quoted(*, is_regex: bool, start_line: int, start_col: int) -> str:
        nonlocal i, line, col
        # Assumes text[i] is the opening '"'
        i += 1
        col += 1
        chars: list[str] = []
        while i < n:
            ch = text[i]
            if ch == '"':
                i += 1
                col += 1
                return "".join(chars)
            if ch == "\\":
                if i + 1 >= n:
                    raise SBPLParseError(
                        "Unterminated escape sequence in string literal",
                        start_line,
                        start_col,
                    )
                nxt = text[i + 1]
                if nxt == '"':
                    chars.append('"')
                elif not is_regex and nxt == "\\":
                    chars.append("\\")
                elif not is_regex and nxt == "n":
                    chars.append("\n")
                elif not is_regex and nxt == "r":
                    chars.append("\r")
                elif not is_regex and nxt == "t":
                    chars.append("\t")
                else:
                    # Preserve regex escapes verbatim (e.g. \., \\, \?, \[, \], \d).
                    # In macOS libsandbox #"..." raw regex literals, only \" is unescaped.
                    chars.append("\\")
                    chars.append(nxt)
                if nxt == "\n":
                    line += 1
                    col = 1
                else:
                    col += 2
                i += 2
                continue
            chars.append(ch)
            if ch == "\n":
                line += 1
                col = 1
            else:
                col += 1
            i += 1
        kind_label = "regex literal" if is_regex else "string literal"
        raise SBPLParseError(f"Unterminated {kind_label}", start_line, start_col)

    while i < n:
        ch = text[i]
        if ch in " \t\r\f\v":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if ch == ";":
            while i < n and text[i] != "\n":
                i += 1
                col += 1
            continue
        if ch == "(":
            tokens.append(Token("LPAREN", "(", line, col))
            i += 1
            col += 1
            continue
        if ch == ")":
            tokens.append(Token("RPAREN", ")", line, col))
            i += 1
            col += 1
            continue
        if ch == "'":
            tokens.append(Token("QUOTE", "'", line, col))
            i += 1
            col += 1
            continue
        if ch == '"':
            start_line, start_col = line, col
            val = read_quoted(is_regex=False, start_line=start_line, start_col=start_col)
            tokens.append(Token("STRING", val, start_line, start_col))
            continue
        if ch == "#" and i + 1 < n and text[i + 1] == '"':
            start_line, start_col = line, col
            i += 1
            col += 1
            val = read_quoted(is_regex=True, start_line=start_line, start_col=start_col)
            tokens.append(Token("REGEX", val, start_line, start_col))
            continue

        # Atom / symbol / number / #t / #f
        start_line, start_col = line, col
        start = i
        while i < n and not text[i].isspace() and text[i] not in _DELIMITERS:
            i += 1
            col += 1
        atom = text[start:i]
        if not atom:
            raise SBPLParseError(f"Unexpected character {ch!r}", start_line, start_col)
        tokens.append(Token("ATOM", atom, start_line, start_col))

    return tokens


# ---------------------------------------------------------------------------
# Recursive-Descent S-Expression Parser
# ---------------------------------------------------------------------------


class _SExprParser:
    def __init__(self, tokens: list[Token]) -> None:
        self._tokens = tokens
        self._pos = 0

    def parse_all(self) -> list[SExpr]:
        forms: list[SExpr] = []
        while self._pos < len(self._tokens):
            forms.append(self._parse_expr())
        return forms

    def _parse_expr(self) -> SExpr:
        tok = self._tokens[self._pos]
        if tok.kind == "LPAREN":
            return self._parse_list()
        if tok.kind == "RPAREN":
            raise SBPLParseError("Unexpected ')'", tok.line, tok.col)
        if tok.kind == "QUOTE":
            self._pos += 1
            if self._pos >= len(self._tokens):
                raise SBPLParseError(
                    "Unexpected EOF after quote '''", tok.line, tok.col
                )
            inner = self._parse_expr()
            return SExprQuote(inner=inner, line=tok.line, col=tok.col)
        if tok.kind == "STRING":
            self._pos += 1
            return SExprString(value=tok.value, line=tok.line, col=tok.col)
        if tok.kind == "REGEX":
            self._pos += 1
            return SExprRegex(pattern=tok.value, line=tok.line, col=tok.col)
        if tok.kind == "ATOM":
            self._pos += 1
            return SExprAtom(value=tok.value, line=tok.line, col=tok.col)
        raise SBPLParseError(f"Unknown token kind {tok.kind}", tok.line, tok.col)

    def _parse_list(self) -> SExprList:
        open_tok = self._tokens[self._pos]
        self._pos += 1
        items: list[SExpr] = []
        while self._pos < len(self._tokens):
            if self._tokens[self._pos].kind == "RPAREN":
                self._pos += 1
                return SExprList(items=tuple(items), line=open_tok.line, col=open_tok.col)
            items.append(self._parse_expr())
        raise SBPLParseError(
            "Unterminated '(' (missing closing ')')", open_tok.line, open_tok.col
        )


def parse_sexprs(text: str) -> list[SExpr]:
    """Parse SBPL text into a list of raw top-level S-expressions."""
    tokens = tokenize_sbpl(text)
    return _SExprParser(tokens).parse_all()


# ---------------------------------------------------------------------------
# SBPL Profile Semantic AST Construction
# ---------------------------------------------------------------------------


_COMBINATOR_KINDS = frozenset({"require-all", "require-any", "require-not"})

_MULTI_SCALAR_KINDS = frozenset(
    {
        "fcntl-command",
        "ioctl-command",
        "fsctl-command",
    }
)


def _extract_param_ref(expr: SExpr) -> str | None:
    """If `expr` is `(param "NAME")`, return `NAME`; otherwise None."""
    if not isinstance(expr, SExprList) or len(expr.items) != 2:
        return None
    head, arg = expr.items
    if isinstance(head, SExprAtom) and head.value == "param":
        if isinstance(arg, SExprString):
            return arg.value
        if isinstance(arg, SExprAtom):
            return arg.value
    return None


def _resolve_scalar(
    expr: SExpr, params: dict[str, str]
) -> tuple[str | None, bool, str | None]:
    """Resolve a scalar operand, expanding `(param "NAME")` if present.

    Returns `(resolved_value, is_regex_literal, param_name)`.
    """
    param_name = _extract_param_ref(expr)
    if param_name is not None:
        return params.get(param_name), False, param_name
    if isinstance(expr, SExprRegex):
        return expr.pattern, True, None
    if isinstance(expr, SExprString):
        return expr.value, False, None
    if isinstance(expr, SExprAtom):
        return expr.value, False, None
    if isinstance(expr, SExprQuote):
        return sexpr_to_str(expr), False, None
    return None, False, None


def _parse_modifier(expr: SExprList, params: dict[str, str]) -> SBPLModifier:
    """Parse a `(with ...)` modifier form."""
    if len(expr.items) < 2:
        return SBPLModifier(kind="with", value=None, raw=sexpr_to_str(expr))
    mod_kind_expr = expr.items[1]
    mod_kind = (
        mod_kind_expr.value
        if isinstance(mod_kind_expr, (SExprAtom, SExprString))
        else sexpr_to_str(mod_kind_expr)
    )
    if len(expr.items) == 2:
        return SBPLModifier(kind=mod_kind, value=None, raw=sexpr_to_str(expr))
    if len(expr.items) == 3:
        val, _, _ = _resolve_scalar(expr.items[2], params)
        if val is None:
            val = sexpr_to_str(expr.items[2])
        return SBPLModifier(kind=mod_kind, value=val, raw=sexpr_to_str(expr))
    rest_vals = []
    for item in expr.items[2:]:
        value, _, name = _resolve_scalar(item, params)
        rest_vals.append(value if name is not None and value is not None else sexpr_to_str(item))
    return SBPLModifier(
        kind=mod_kind,
        value=" ".join(rest_vals),
        raw=sexpr_to_str(expr),
    )


def _parse_filter(expr: SExpr, params: dict[str, str]) -> SBPLFilter:
    """Recursively convert an S-expression into a structured `SBPLFilter`."""
    raw = sexpr_to_str(expr)

    if not isinstance(expr, SExprList) or not expr.items:
        val, is_re, _ = _resolve_scalar(expr, params)
        return SBPLFilter(kind="raw", value=val, is_regex_literal=is_re, raw=raw)

    head_expr = expr.items[0]
    head = head_expr.value if isinstance(head_expr, SExprAtom) else sexpr_to_str(head_expr)
    args = expr.items[1:]

    # Standalone `(param "NAME")`
    if head == "param" and len(args) == 1:
        param_name = _extract_param_ref(expr)
        return SBPLFilter(
            kind="param",
            value=params.get(param_name) if param_name is not None else None,
            param_name=param_name,
            raw=raw,
        )

    # Boolean combinators
    if head in _COMBINATOR_KINDS:
        return SBPLFilter(
            kind=head,
            children=[_parse_filter(child, params) for child in args],
            raw=raw,
        )

    # The AST has a single param_name and is_regex_literal slot per predicate.
    # Keep each operand on its own branch when parameters or raw/string regex
    # literals are mixed so rebinding or rendering affects that branch alone.
    # A multi-value predicate is a disjunction even under require-not.
    has_param = any(_extract_param_ref(arg) is not None for arg in args)
    has_mixed_regex = (
        any(isinstance(arg, SExprRegex) for arg in args)
        and not all(isinstance(arg, SExprRegex) for arg in args)
    )
    if len(args) > 1 and (has_param or has_mixed_regex):
        if head in _MULTI_SCALAR_KINDS or head in {
            "literal", "path", "subpath", "path-ancestors", "regex", "vnode-type"
        }:
            branches = []
            for arg in args:
                if isinstance(arg, SExprList) and _extract_param_ref(arg) is None:
                    raise SBPLParseError(f"Expected scalar for {head}", arg.line, arg.col)
                operand = SExprList((head_expr, arg), expr.line, expr.col)
                branches.append(_parse_filter(operand, params))
            return SBPLFilter(kind="require-any", children=branches, raw=raw)

    # Single-argument filter (most path/regex/mach/sysctl/vnode predicates)
    if len(args) == 1:
        arg = args[0]
        if isinstance(arg, SExprList) and _extract_param_ref(arg) is None:
            return SBPLFilter(
                kind=head,
                children=[_parse_filter(arg, params)],
                raw=raw,
            )
        val, is_re, param_name = _resolve_scalar(arg, params)
        return SBPLFilter(
            kind=head,
            value=val,
            values=[val] if head in _MULTI_SCALAR_KINDS and val is not None else [],
            is_regex_literal=is_re,
            param_name=param_name,
            raw=raw,
        )

    # Multi-argument filters: may mix scalar qualifiers and nested filter lists
    # e.g. `(local unix-socket (subpath (param "UNIX_SOCKET_PATH_0")))`,
    #      `(remote ip "localhost:8080")`, `(literal "/a" "/b")`
    scalars: list[str] = []
    children: list[SBPLFilter] = []
    scalar_is_re: list[bool] = []
    # Mixed qualifiers are not necessarily alternatives. Preserve the raw
    # expression and all parameter references without assigning the last
    # binding to the entire scalar vector.
    for arg in args:
        if isinstance(arg, SExprList) and _extract_param_ref(arg) is None:
            children.append(_parse_filter(arg, params))
        else:
            v, is_re, pn = _resolve_scalar(arg, params)
            scalar_is_re.append(is_re)
            if pn is not None:
                children.append(_parse_filter(arg, params))
            scalars.append(v if v is not None else sexpr_to_str(arg))

    return SBPLFilter(
        kind=head,
        value=scalars[0] if len(scalars) == 1 else None,
        values=scalars,
        is_regex_literal=bool(scalar_is_re) and all(scalar_is_re),
        children=children,
        raw=raw,
    )


def _parse_rule(
    expr: SExprList,
    *,
    params: dict[str, str],
    order: int,
    condition: str | None = None,
) -> SBPLRule:
    head = expr.items[0]
    assert isinstance(head, SExprAtom)
    action = head.value
    operations: list[str] = []
    filters: list[SBPLFilter] = []
    modifiers: list[SBPLModifier] = []

    idx = 1
    while idx < len(expr.items) and isinstance(expr.items[idx], SExprAtom):
        op_atom = expr.items[idx]
        assert isinstance(op_atom, SExprAtom)
        operations.append(op_atom.value)
        idx += 1

    for item in expr.items[idx:]:
        if (
            isinstance(item, SExprList)
            and item.items
            and isinstance(item.items[0], SExprAtom)
            and item.items[0].value == "with"
        ):
            modifiers.append(_parse_modifier(item, params))
        else:
            filters.append(_parse_filter(item, params))

    return SBPLRule(
        action=action,
        operations=operations,
        filters=filters,
        modifiers=modifiers,
        condition=condition,
        order=order,
        line=expr.line,
        raw=sexpr_to_str(expr),
    )


def parse_sbpl(
    text: str,
    *,
    params: dict[str, str] | None = None,
) -> ParsedSBPLProfile:
    """Parse an SBPL profile string into a `ParsedSBPLProfile` AST.

    If `params` is provided, `(param "NAME")` references inside filters and
    modifiers are resolved to their bound string values while recording
    `param_name` on the AST node.
    """
    param_map = dict(params) if params is not None else {}
    forms = parse_sexprs(text)
    profile = ParsedSBPLProfile(
        params=param_map,
        raw_profile=text,
    )

    def handle_form(form: SExpr, condition: str | None = None) -> None:
        if not isinstance(form, SExprList) or not form.items:
            profile.extra_forms.append(sexpr_to_str(form))
            return
        head = form.items[0]
        if not isinstance(head, SExprAtom):
            profile.extra_forms.append(sexpr_to_str(form))
            return

        tag = head.value
        if tag == "version" and len(form.items) == 2 and isinstance(form.items[1], SExprAtom):
            try:
                profile.version = int(form.items[1].value)
            except ValueError as exc:
                raise SBPLParseError(
                    f"Invalid SBPL version {form.items[1].value!r}",
                    form.items[1].line,
                    form.items[1].col,
                ) from exc
            return

        if tag == "import" and len(form.items) == 2:
            val, _, _ = _resolve_scalar(form.items[1], param_map)
            profile.imports.append(val if val is not None else sexpr_to_str(form.items[1]))
            return

        if tag in ("allow", "deny"):
            rule = _parse_rule(
                form,
                params=param_map,
                order=len(profile.rules),
                condition=condition,
            )
            if "default" in rule.operations:
                profile.default_action = rule.action
            profile.rules.append(rule)
            return

        if tag == "if" and len(form.items) in (3, 4):
            cond_str = sexpr_to_str(form.items[1])
            then_cond = cond_str if condition is None else f"(and {condition} {cond_str})"
            handle_form(form.items[2], condition=then_cond)
            if len(form.items) == 4:
                else_cond = (
                    f"(not {cond_str})"
                    if condition is None
                    else f"(and {condition} (not {cond_str}))"
                )
                handle_form(form.items[3], condition=else_cond)
            return

        if tag == "begin":
            for sub in form.items[1:]:
                handle_form(sub, condition=condition)
            return

        profile.extra_forms.append(sexpr_to_str(form))

    for top in forms:
        handle_form(top)

    return profile


def parse_sbpl_file(
    path: str | Path,
    *,
    params: dict[str, str] | None = None,
) -> ParsedSBPLProfile:
    """Read and parse an `.sbpl` file from disk."""
    content = Path(path).read_text(encoding="utf-8")
    return parse_sbpl(content, params=params)
