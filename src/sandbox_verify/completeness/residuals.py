"""Exact selector residuals (Sections 2.1 and 5.2, L3).

There are two alphabets. First determinize the character tests together,
intersecting with the valid-name language. A realizable vector of test results
is a letter of the component automaton. Minimize the latter as a Moore machine
whose output is the *whole* membership vector, not its disjunction.

Paths are component tuples. An absolute string is also accepted on input.
Backslash quotes one character in a glob. Literal and Subpath never unquote.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

Path = tuple[str, ...]
PathInput = str | Sequence[str]
_Subset = frozenset[int]
_ANY = object()


def _parts(value: PathInput) -> Path:
    if isinstance(value, str):
        if not value.startswith("/"):
            raise ValueError("expected an absolute path")
        return () if value == "/" else tuple(value[1:].split("/"))
    return tuple(value)


def _check_text(text: str) -> None:
    if not isinstance(text, str) or not text or "/" in text or "\0" in text:
        raise ValueError("expected a nonempty component without slash or NUL")
    if any("\ud800" <= c <= "\udfff" for c in text):
        raise ValueError("surrogates are not Unicode scalar values")


def _check_name(name: str) -> None:
    _check_text(name)
    if name in (".", ".."):
        raise ValueError("dot and dot-dot are not names")


def as_path(value: PathInput) -> Path:
    """Validate a word over N without filesystem resolution or normalization."""
    parts = _parts(value)
    for name in parts:
        _check_name(name)
    return parts


@dataclass(frozen=True)
class Literal:
    path: Path

    def __init__(self, path: PathInput):
        object.__setattr__(self, "path", as_path(path))


@dataclass(frozen=True)
class Subpath:
    path: Path

    def __init__(self, path: PathInput):
        object.__setattr__(self, "path", as_path(path))


@dataclass(frozen=True)
class Glob:
    segments: tuple[str, ...]

    def __init__(self, segments: PathInput):
        parts = _parts(segments)
        for segment in parts:
            if segment != "**":
                _check_name(segment)
                _compile_name(_NFA(), segment, glob=True)  # Reject malformed ASTs early.
        object.__setattr__(self, "segments", parts)


Selector = Literal | Subpath | Glob


class _NFA:
    """State zero is the common start. Labels are characters or test IDs."""

    def __init__(self):
        self.eps: list[set[int]] = [set()]
        self.edges: list[dict[object, set[int]]] = [{}]

    def new(self) -> int:
        self.eps.append(set())
        self.edges.append({})
        return len(self.eps) - 1

    def edge(self, src: int, label: object, dst: int) -> None:
        self.edges[src].setdefault(label, set()).add(dst)

    def closure(self, states: set[int]) -> _Subset:
        todo = list(states)
        while todo:
            for dst in self.eps[todo.pop()]:
                if dst not in states:
                    states.add(dst)
                    todo.append(dst)
        return frozenset(states)

    def step(self, states: _Subset, labels: tuple[str, ...] | _Subset) -> _Subset:
        targets = set()
        for src in states:
            edges = self.edges[src]
            targets.update(edges.get(_ANY, ()))
            for label in labels:
                targets.update(edges.get(label, ()))
        return self.closure(targets)


def _compile_name(nfa: _NFA, text: str, *, glob: bool) -> int:
    """Append a Thompson fragment and return its unique accepting position."""
    pos = nfa.new()
    nfa.eps[0].add(pos)
    # Each open choice saves its branch start, join and whether a comma occurred.
    choices: list[tuple[int, int, bool]] = []
    chars = iter(text)
    previous_star = False
    for c in chars:
        if glob and c == "*":
            if previous_star:
                raise ValueError("** must be an entire recursive segment")
            end = nfa.new()
            nfa.eps[pos].add(end)
            nfa.edge(end, _ANY, end)
            pos = end
            previous_star = True
            continue
        previous_star = False
        if glob and c == "{":
            choices.append((pos, nfa.new(), False))
        elif glob and c in ",}":
            if not choices:
                raise ValueError("unexpected choice delimiter")
            start, join, has_comma = choices.pop()
            if start == pos:
                raise ValueError("empty choice branch")
            nfa.eps[pos].add(join)
            if c == ",":
                choices.append((start, join, True))
                pos = start
            else:
                if not has_comma:
                    raise ValueError("choice requires at least two branches")
                pos = join
        else:
            label: object = _ANY if glob and c == "?" else c
            if glob and c == "\\":
                label = next(chars, None)
                if label is None:
                    raise ValueError("incomplete character quote")
            end = nfa.new()
            nfa.edge(pos, label, end)
            pos = end
    if choices:
        raise ValueError("unclosed choice")
    return pos


def _characters(nfa: _NFA) -> list[str]:
    """One representative for every possible character transition, plus dot."""
    used = {k for edges in nfa.edges for k in edges if isinstance(k, str)}
    used.add(".")
    # All remaining scalars have the same transitions. Prefer a readable witness.
    for codes in (range(97, 123), range(1, 0x110000)):
        for code in codes:
            if code != ord("/") and not 0xD800 <= code <= 0xDFFF and chr(code) not in used:
                used.add(chr(code))
                return sorted(used)
    return sorted(used)


def _name_classes(nfa: _NFA, tests: _Subset) -> dict[_Subset, str]:
    """Enumerate exactly the realizable sets of true name tests.

    The second coordinate of each BFS state is a DFA for N. Its states are
    the three exceptional prefixes and None for an irrevocably valid name.
    Omitting this coordinate can lose valid witnesses, e.g. for '*'.
    """
    chars = _characters(nfa)
    start = nfa.closure({0})
    queue = deque([(start, "", "")])
    seen = {(start, "")}
    witnesses: dict[_Subset, str] = {}
    while queue:
        states, prefix, word = queue.popleft()
        if prefix is None:
            witnesses.setdefault(states & tests, word)
        for c in chars:
            dest = nfa.step(states, (c,))
            tag = prefix + "." if c == "." and prefix in ("", ".") else None
            if (dest, tag) not in seen:
                seen.add((dest, tag))
                queue.append((dest, tag, word + c))
    return witnesses


def _compile(selectors: tuple[Selector, ...]) -> tuple[_NFA, _Subset, _NFA, list[int]]:
    names, paths = _NFA(), _NFA()
    tests: dict[tuple[bool, str], int] = {}
    finals = []
    for selector in selectors:
        glob = isinstance(selector, Glob)
        if not isinstance(selector, (Literal, Subpath, Glob)):
            raise TypeError("expected a Literal, Subpath or Glob")
        parts = selector.segments if glob else selector.path
        pos = paths.new()
        paths.eps[0].add(pos)
        for part in parts:
            end = paths.new()
            if glob and part == "**":
                paths.edge(pos, _ANY, pos)
                paths.eps[pos].add(end)
            else:
                key = (glob, part)
                if key not in tests:
                    tests[key] = _compile_name(names, part, glob=glob)
                paths.edge(pos, tests[key], end)
            pos = end
        if isinstance(selector, Subpath):
            paths.edge(pos, _ANY, pos)
        finals.append(pos)
    return names, frozenset(tests.values()), paths, finals


def _partition(keys: Iterable[object]) -> list[int]:
    ids = {}
    return [ids.setdefault(key, len(ids)) for key in keys]


def _minimal_machine(
    paths: _NFA, finals: list[int], letters: Sequence[_Subset]
) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[bool, ...], ...]]:
    # BFS numbering also fixes the order of the shortest representatives.
    subsets = [paths.closure({0})]
    indices = {subsets[0]: 0}
    rows, outputs = [], []
    for states in subsets:
        outputs.append(tuple(i in states for i in finals))
        row = []
        for letter in letters:
            dst = paths.step(states, letter)
            if dst not in indices:
                indices[dst] = len(subsets)
                subsets.append(dst)
            row.append(indices[dst])
        rows.append(row)

    # At round h a block agrees on all suffixes of length <= h. At the
    # fixed point this is a right congruence, hence agreement on all suffixes.
    blocks = _partition(outputs)
    while True:
        refined = _partition(
            (blocks[i], tuple(blocks[j] for j in row)) for i, row in enumerate(rows)
        )
        if refined == blocks:
            break
        blocks = refined
    first = {}
    for i, block in enumerate(blocks):
        first.setdefault(block, i)
    transitions = tuple(tuple(blocks[j] for j in rows[i]) for i in first.values())
    return transitions, tuple(outputs[i] for i in first.values())


class ResidualAutomaton:
    """Minimal reachable component DFA. State 0 denotes the empty prefix."""

    def __init__(self, selectors: Iterable[Selector]):
        self.selectors = tuple(selectors)
        self._names, self._tests, paths, finals = _compile(self.selectors)
        classes = _name_classes(self._names, self._tests)
        self.alphabet = tuple(classes.values())
        self._columns = {mask: i for i, mask in enumerate(classes)}
        self.transitions, self.outputs = _minimal_machine(paths, finals, tuple(classes))
        reps: dict[int, Path] = {0: ()}
        queue = deque([0])
        while queue:
            src = queue.popleft()
            for name, dst in zip(self.alphabet, self.transitions[src]):
                if dst not in reps:
                    reps[dst] = reps[src] + (name,)
                    queue.append(dst)
        self.representatives = tuple(reps[i] for i in range(len(self.transitions)))
        self.d_sel = max(map(len, self.representatives))

    @property
    def state_count(self) -> int:
        return len(self.transitions)

    def metrics(self) -> dict[str, int]:
        return {"D_sel": self.d_sel, "residual_count": self.state_count}

    def transition(self, state: int, name: str) -> int:
        _check_name(name)
        states = self._names.closure({0})
        for c in name:
            states = self._names.step(states, (c,))
        return self.transitions[state][self._columns[states & self._tests]]

    def residual(self, path: PathInput, state: int = 0) -> int:
        for name in _parts(path):
            state = self.transition(state, name)
        return state

    def membership(self, path: PathInput, state: int = 0) -> tuple[bool, ...]:
        return self.outputs[self.residual(path, state)]

    def contract_path(self, path: PathInput) -> Path:
        """Erase loops, keeping a subsequence, possibly longer than a shortest rep.

        The stack ends in R(prefix) after every input component. On a repeat,
        popping to the earlier occurrence leaves that state unchanged. Since
        the minimized DFA is deterministic, *every* continuation has identical
        output before and after contraction. No filesystem equality is implied.
        """
        stack = [0]
        index = {0: 0}
        result = []
        for name in _parts(path):
            dst = self.transition(stack[-1], name)
            if dst in index:
                while len(result) > index[dst]:
                    result.pop()
                    del index[stack.pop()]
            else:
                result.append(name)
                stack.append(dst)
                index[dst] = len(result)
        return tuple(result)


def contract_path(u: PathInput, selectors: Iterable[Selector]) -> Path:
    return ResidualAutomaton(selectors).contract_path(u)
