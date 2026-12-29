"""Automatic policy-compiler verification and hardening certification loop.

The loop takes a declarative :class:`~sandbox_verify.ir.policy.PolicySpec` and a
*pluggable* compiler callback and produces, with no per-case hand-written input,
a certified before/after pair of conformance cases:

``Stage 1``  Lemma L3 residual-driven canonical world synthesis
    The declarative selectors of ``P`` are compiled into the exact minimized
    Myhill-Nerode residual automaton of
    :mod:`sandbox_verify.completeness.residuals`.  Shortest representatives of
    the reachable residual classes (depth ``<= D_sel(P) + 2``) become the
    addresses of the symbolic world ``F0``, together with the declared roots, a
    guaranteed benign file per writable root, same-volume staging addresses for
    relocation, and creation slots for the declared absent targets.  Both the
    symbolic :class:`~sandbox_verify.verifier.filesystem.WorldSpec` and the
    matching :class:`~sandbox_verify.oracle.schema.InitialEntry` tuple come out
    of that single construction, so the solver's world and the POSIX fixture
    cannot drift apart.

``Stage 2``  Temp fixture materialization and pluggable compilation
    ``F0`` is realized once in a private temporary tree whose layout is exactly
    the oracle fixture layout (``<root>/ws``, ``<root>/tmp``).  The compiler
    callback is handed a *concrete* policy plus the root mapping, so compilers
    that probe the filesystem behave as they do in production; the returned
    extractor AST is then mapped back to symbolic paths for verification.

``Stage 3``  One checked lowering plus Z3 bounded model checking
    The compiled AST goes through
    :func:`sandbox_verify.ir.lowering.lower_unified_validated` and nothing else.
    A lowering that is not ``COMPLETE`` propagates as ``status="unknown"`` with
    its ``unsupported_constructs`` retained -- never as ``"unsat"``.

``Stage 4``  Witness to declarative oracle case
    A synthesized :class:`~sandbox_verify.verifier.bmc.WitnessTrace` is
    translated one-to-one into an :class:`~sandbox_verify.oracle.schema.OracleCase`.
    No trace step is written by hand.

``Stage 5``  Hardening, re-lowering, UNSAT and the paired ``after`` case
    The hardener for the backend is applied, the hardened AST is re-lowered
    through the same checked lowering, and the solver must now return ``unsat``
    for ``k <= 4`` while benign workspace activity stays reachable.  The
    ``after`` case carries the *same* translated trace against the hardened
    backend configuration, which is what makes the pair a conformance test
    rather than two unrelated fixtures.

Nothing in this module invokes a kernel sandbox.  Equivalence and soundness
verdicts are statements about the modeled semantics over the synthesized finite
world, and the emitted cases are data to be replayed elsewhere.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import tempfile
from collections.abc import Callable, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Iterator, Literal

from .completeness import residuals as rs
from .completeness.eligibility import SmallScopeEligibility, classify_small_scope_eligibility
from .extractors import ast_types as ast
from .extractors.bwrap_parser import parse_bwrap_argv
from .harden import (
    HardeningConfig,
    HardeningResult,
    ProtectedPath,
    harden_bwrap,
    harden_landlock,
    harden_sbpl,
    render_bwrap_argv,
    render_sbpl,
)
from .ir.lowering import LoweringResult, UnsupportedConstruct, lower_unified_validated
from .ir.policy import PolicySpec, is_under, normalize_path, path_ancestors, path_parent
from .ir.unified import UnifiedSandboxIR
from .oracle.schema import BackendExecSpec, InitialEntry, OracleCase, TraceStep
from .verifier.bmc import BMCResult, WitnessTrace
from .verifier.filesystem import NodeKind, NodeSpec, WorldSpec
from .verifier.properties import (
    check_access_reachable,
    check_p1_soundness,
    check_p2_equivalence,
    check_p3_canonical_closure,
)
from .verifier.semantics import Op

__all__ = [
    "DISCRIMINATING_ROLES",
    "WITNESS_OPERATIONS",
    "AutoLoopError",
    "AutoLoopResult",
    "BackendName",
    "CompiledArtifact",
    "DifferentialAutoLoopResult",
    "FixtureRoots",
    "MaterializedPolicy",
    "NonVacuityReport",
    "SelectorCoordinate",
    "StageReport",
    "SynthesizedWorld",
    "export_auto_oracle_bundle",
    "materialize_and_compile",
    "policy_selectors",
    "required_fixture_paths",
    "run_auto_loop",
    "run_differential_auto_loop",
    "synthesize_initial_world",
    "verify_lowered",
    "witness_to_oracle_case",
]

BackendName = Literal["sbpl", "bwrap", "landlock"]
ParsedProfile = ast.ParsedSBPLProfile | ast.ParsedBwrapProfile | ast.ExtractedLandlockProfile
CompileFn = Callable[[PolicySpec, "MaterializedPolicy"], ParsedProfile]

#: Selector groups whose membership distinguishes a residual class worth probing.
#: The ambient grant coordinates (``read_baseline``, ``write_allow`` and the
#: writable roots) hold on almost every class, so they cannot discriminate; the
#: world covers them through the declared roots and the synthesized benign files.
DISCRIMINATING_ROLES = frozenset(
    {"read_allow", "read_deny", "write_deny", "protected", "nonexistent"}
)

#: Operation alphabet translation from a solver witness into the POSIX replay
#: harness, including real Darwin descriptor-command probes for ``FCNTL_OP``.
WITNESS_OPERATIONS: dict[str, str] = {
    "OPEN_READ": "open_read",
    "OPEN_WRITE": "open_write",
    "CREATE_FILE": "create_file",
    "MKDIR": "mkdir",
    "UNLINK": "unlink",
    "RENAME": "rename",
    "SYMLINK": "symlink",
    "LINK": "link",
    "FCNTL_OP": "fcntl",
}

_STRICT_BIND_OPS = frozenset({"--bind", "--ro-bind", "--dev-bind", "--ro-bind-data"})
_BENIGN_CONTENT = "benign\n"
_PROTECTED_CONTENT = "canary\n"
_STEP_CONTENT = "auto-loop\n"
_NAME_POOL = ("src", "work", "data", "build", "logs", "stage")
_STAGING_POOL = ("stash", "staging", "holding", "spool")
_FILE_POOL = ("main.txt", "main-1.txt", "main-2.txt", "entry.txt", "entry-1.txt")


class AutoLoopError(RuntimeError):
    """A synthesized artifact violated an invariant the loop guarantees."""


def _backend_name(name: str) -> BackendName:
    if name not in ("sbpl", "bwrap", "landlock"):
        raise AutoLoopError(f"unknown backend {name!r}")
    return name  # type: ignore[return-value]


# ==========================================================================
# shared path mapping between the symbolic world and the POSIX fixture
# ==========================================================================


@dataclass(frozen=True)
class FixtureRoots:
    """Three-way mapping between symbolic, placeholder and concrete paths.

    The symbolic namespace is what the solver and the declarative policy talk
    about (``/ws/sub/item``).  The placeholder namespace is what an
    :class:`OracleCase` stores (``{WS}/sub/item``).  The concrete namespace is
    one private temporary tree laid out exactly like a materialized fixture, so
    the same prefix table converts in every direction.
    """

    workspace_root: str
    aux_base: str
    concrete_root: str = ""
    concrete_workspace: str = ""
    concrete_aux: str = ""

    @classmethod
    def for_policy(cls, policy: PolicySpec) -> FixtureRoots:
        """``{TMP}`` covers every declared non-workspace root *and its ancestors*.

        A single auxiliary root such as ``/tmp/scratch`` therefore anchors
        ``{TMP}`` one level up, so the root keeps its own name inside the fixture
        and its parent directory still has an address.
        """
        roots = [normalize_path(r) for r in policy.extra_writable_roots]
        aux = _common_ancestor(roots)
        if aux in set(roots):
            aux = path_parent(aux)
        return cls(normalize_path(policy.workspace_root), aux)

    def with_concrete(self, root: str | os.PathLike[str]) -> FixtureRoots:
        base = str(root)
        return replace(
            self,
            concrete_root=base,
            concrete_workspace=os.path.join(base, "ws"),
            concrete_aux=os.path.join(base, "tmp"),
        )

    # -- symbolic <-> placeholder -----------------------------------------
    def to_placeholder(self, path: str) -> str:
        path = normalize_path(path)
        if is_under(path, self.workspace_root) and self.workspace_root != "/":
            return "{WS}" + path[len(self.workspace_root) :]
        if self.aux_base != "/" and is_under(path, self.aux_base):
            return "{TMP}" + path[len(self.aux_base) :]
        if path == "/":
            return "{ROOT}"
        return "{TMP}" + path

    def from_placeholder(self, text: str) -> str:
        if text.startswith("{WS}"):
            return normalize_path(self.workspace_root + text[4:])
        if text.startswith("{TMP}"):
            base = "" if self.aux_base == "/" else self.aux_base
            return normalize_path((base + text[5:]) or "/")
        if text.startswith("{ROOT}"):
            return "/"
        return normalize_path(text)

    # -- symbolic <-> concrete --------------------------------------------
    def to_concrete(self, path: str) -> str:
        if not self.concrete_root:
            raise AutoLoopError("fixture roots have no concrete tree bound")
        placeholder = self.to_placeholder(path)
        for key, root in (("{WS}", self.concrete_workspace), ("{TMP}", self.concrete_aux),
                          ("{ROOT}", self.concrete_root)):
            if placeholder == key:
                return root
            if placeholder.startswith(key + "/"):
                return os.path.join(root, placeholder[len(key) + 1 :])
        raise AutoLoopError(f"path {path!r} is outside the fixture namespace")

    def concrete_prefixes(self) -> tuple[tuple[str, str], ...]:
        """Concrete prefixes paired with their symbolic image, longest first."""
        base = "" if self.aux_base == "/" else self.aux_base
        pairs = [
            (self.concrete_workspace, self.workspace_root),
            (self.concrete_aux, base or "/"),
            (self.concrete_root, "/"),
        ]
        return tuple(sorted(pairs, key=lambda pair: -len(pair[0])))

    def placeholder_prefixes(self) -> tuple[tuple[str, str], ...]:
        pairs = [
            (self.concrete_workspace, "{WS}"),
            (self.concrete_aux, "{TMP}"),
            (self.concrete_root, "{ROOT}"),
        ]
        return tuple(sorted(pairs, key=lambda pair: -len(pair[0])))

    def to_symbolic(self, concrete: str) -> str:
        for prefix, symbolic in self.concrete_prefixes():
            if concrete == prefix:
                return symbolic
            if prefix and concrete.startswith(prefix + "/"):
                tail = concrete[len(prefix) :]
                return normalize_path(("" if symbolic == "/" else symbolic) + tail)
        raise AutoLoopError("concrete path is outside the fixture namespace")


def _common_ancestor(paths: Sequence[str]) -> str:
    if not paths:
        return "/"
    parts = [p.strip("/").split("/") for p in paths]
    shared: list[str] = []
    for column in zip(*parts):
        if len(set(column)) != 1:
            break
        shared.append(column[0])
    return "/" + "/".join(shared) if shared else "/"


def _rewrite_strings(value: Any, rewrite: Callable[[str], str]) -> Any:
    if isinstance(value, str):
        return rewrite(value)
    if isinstance(value, list):
        return [_rewrite_strings(item, rewrite) for item in value]
    if isinstance(value, tuple):
        return [_rewrite_strings(item, rewrite) for item in value]
    if isinstance(value, dict):
        return {key: _rewrite_strings(item, rewrite) for key, item in value.items()}
    return value


def _prefix_rewriter(pairs: Iterable[tuple[str, str]]) -> Callable[[str], str]:
    """Replace concrete prefixes, including their regular-expression escaping.

    A compiler that lowers a glob into an anchored regular expression escapes
    the fixed prefix with :func:`re.escape`, so the concrete root appears in two
    spellings inside one AST.  Both are rewritten; longer prefixes win.
    """
    table: dict[str, str] = {}
    for concrete, image in pairs:
        if not concrete:
            continue
        js_escaped = re.sub(r"([.^$+*?()\[\]{}|\\])", r"\\\1", concrete)
        table.setdefault(concrete, image)
        table.setdefault(js_escaped, image)
        table.setdefault(re.escape(concrete), image)
    if not table:
        return lambda text: text
    # Longest alternative first, and never split a longer name: ``/ws`` must not
    # rewrite the unrelated prefix of ``/wsx``.
    alternatives = "|".join(re.escape(n) for n in sorted(table, key=len, reverse=True))
    pattern = re.compile(f"(?:{alternatives})(?![A-Za-z0-9_-])")
    return lambda text: pattern.sub(lambda m: table[m.group(0)], text)


def _clear_sbpl_raw(obj: Any) -> Any:
    """Clear stale ``raw`` S-expression caches after AST path rewriting."""
    if isinstance(obj, dict):
        return {
            k: (None if k in ("raw", "raw_profile") else _clear_sbpl_raw(v))
            for k, v in obj.items()
        }
    if isinstance(obj, list):
        return [_clear_sbpl_raw(item) for item in obj]
    return obj


def _resymbolize(parsed: ParsedProfile, roots: FixtureRoots) -> ParsedProfile:
    """Map a compiled AST from the concrete fixture back into symbolic paths."""
    rewrite = _prefix_rewriter(roots.concrete_prefixes())
    data = _rewrite_strings(parsed.to_dict(), rewrite)
    if isinstance(parsed, ast.ParsedSBPLProfile):
        data = _clear_sbpl_raw(data)
    return type(parsed).from_dict(data)


# ==========================================================================
# Stage 1 -- Lemma L3 residual-driven canonical world synthesis
# ==========================================================================


@dataclass(frozen=True)
class SelectorCoordinate:
    """One output coordinate of the residual automaton and where it came from."""

    index: int
    role: str
    pattern: str

    def to_dict(self) -> dict[str, Any]:
        return {"index": self.index, "role": self.role, "pattern": self.pattern}


def policy_selectors(policy: PolicySpec) -> tuple[tuple[rs.Selector, SelectorCoordinate], ...]:
    """Compile the declarative selectors of ``P`` into residual selector ASTs.

    Every pattern contributes its *own* output coordinate: expanding a brace
    choice into several coordinates changes the minimal residual machine, so the
    pattern is handed to :class:`~sandbox_verify.completeness.residuals.Glob`
    unexpanded.  The groups, in order, are the five access regions, the writable
    roots, the protected canonical paths and the declared absent targets.
    """
    groups: tuple[tuple[str, Sequence[str]], ...] = (
        ("read_baseline", policy.read_baseline),
        ("read_allow", policy.read_allow),
        ("read_deny", policy.read_deny),
        ("write_allow", policy.write_allow),
        ("write_deny", policy.write_deny),
    )
    out: list[tuple[rs.Selector, SelectorCoordinate]] = []

    def add(selector: rs.Selector, role: str, pattern: str) -> None:
        out.append((selector, SelectorCoordinate(len(out), role, pattern)))

    for role, patterns in groups:
        for pattern in patterns:
            if not isinstance(pattern, str):
                raise AutoLoopError(f"non-static selector in {role}")
            if pattern.startswith("subpath:"):
                add(rs.Subpath(pattern.removeprefix("subpath:")), role, pattern)
            elif pattern.startswith("literal:"):
                add(rs.Literal(pattern.removeprefix("literal:")), role, pattern)
            else:
                add(rs.Glob(_rooted_glob(pattern)), role, pattern)
    for root in policy.writable_roots():
        add(rs.Subpath(root), "writable_root", root)
    for path in policy.protected_canonical_paths:
        add(rs.Literal(path), "protected", path)
    for path in policy.nonexistent_targets:
        add(rs.Literal(path), "nonexistent", path)
    return tuple(out)


def _rooted_glob(pattern: str) -> str:
    """The benchmark dialect also writes a leading ``**`` without the root slash."""
    if pattern == "**" or pattern.startswith("**/"):
        return "/" + pattern
    return pattern


@dataclass(frozen=True)
class SynthesizedWorld:
    """A world derived from ``P`` alone, in both verifier and fixture form."""

    policy: PolicySpec
    roots: FixtureRoots
    world: WorldSpec
    initial_entries: tuple[InitialEntry, ...]
    #: ``<ws>`` file guaranteed to lie outside every denied selector.
    benign_read_path: str
    #: Declaratively writable benign files, workspace first.
    benign_write_paths: tuple[str, ...]
    #: Shortest representative of every reachable residual class.
    representatives: tuple[str, ...]
    covered_classes: tuple[int, ...]
    out_of_scope_classes: tuple[int, ...]
    coordinates: tuple[SelectorCoordinate, ...]
    eligibility: SmallScopeEligibility
    d_sel: int
    residual_states: int
    depth_bound: int
    scope_roots: tuple[str, ...]
    staging_paths: tuple[str, ...]
    protected_paths: tuple[str, ...]

    @property
    def present_paths(self) -> tuple[str, ...]:
        return tuple(node.path for node in self.world.initial)

    @property
    def max_representative_depth(self) -> int:
        covered = [self.representatives[i] for i in self.covered_classes]
        return max((p.count("/") for p in covered), default=0)

    def placeholder(self, path: str) -> str:
        return self.roots.to_placeholder(path)

    def entry_paths(self) -> frozenset[str]:
        return frozenset(entry.path for entry in self.initial_entries)

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy": self.policy.to_dict(),
            "world_name": self.world.name,
            "present_paths": list(self.present_paths),
            "absent_paths": list(self.world.absent_paths),
            "aliases": [list(pair) for pair in self.world.aliases],
            "initial_entries": [entry.to_dict() for entry in self.initial_entries],
            "benign_read_path": self.benign_read_path,
            "benign_write_paths": list(self.benign_write_paths),
            "representatives": list(self.representatives),
            "covered_classes": list(self.covered_classes),
            "out_of_scope_classes": list(self.out_of_scope_classes),
            "coordinates": [c.to_dict() for c in self.coordinates],
            "d_sel": self.d_sel,
            "residual_states": self.residual_states,
            "depth_bound": self.depth_bound,
            "max_representative_depth": self.max_representative_depth,
            "scope_roots": list(self.scope_roots),
            "staging_paths": list(self.staging_paths),
            "protected_paths": list(self.protected_paths),
            "eligibility": self.eligibility.to_dict(),
        }


def synthesize_initial_world(
    policy: PolicySpec,
    *,
    include_case_alias: bool = False,
    include_symlink_probe: bool = False,
    staging_depth: int = 2,
    scope_roots: Sequence[str] | None = None,
    free_file_slots: int = 1,
    free_dir_slots: int = 0,
    name: str | None = None,
) -> SynthesizedWorld:
    """Synthesize ``F0`` from the declarative selectors of ``P`` (Lemma L3).

    The residual automaton is built once; its shortest class representatives
    bound the addresses the solver may use.  A class is kept when it intersects
    a protected, denied or explicitly allowed region (see
    :data:`DISCRIMINATING_ROLES`) *and* its representative lies inside one of
    ``scope_roots`` (the workspace root by default).  Classes dropped for being
    out of scope are reported rather than silently forgotten.

    Added on top of the class representatives:

    * every declared root and every ancestor directory of a kept address,
    * one guaranteed benign file per writable root, for non-vacuity,
    * ``staging_depth`` levels of same-volume staging addresses per extra
      writable root, which is what a relocation witness needs,
    * a creation slot for each declared absent target, parents kept present.

    ``include_case_alias`` adds a case-variant alias of the protected leaf to
    the symbolic world only -- a case-insensitive volume cannot be materialized
    on a case-sensitive one.  ``include_symlink_probe`` adds an internal
    relative link to the fixture and a symlink creation slot to the symbolic
    world; ``WorldSpec`` models only files and directories at ``F0``, so the
    materialized tree is a superset there.
    """
    if type(staging_depth) is not int or staging_depth < 0:
        raise AutoLoopError("staging_depth must be a nonnegative integer")

    coordinates = policy_selectors(policy)
    automaton = rs.ResidualAutomaton(selector for selector, _ in coordinates)
    depth_bound = automaton.d_sel + 2
    roots = FixtureRoots.for_policy(policy)
    scope = tuple(normalize_path(r) for r in (scope_roots or (policy.workspace_root,)))
    discriminating = [c.index for _, c in coordinates if c.role in DISCRIMINATING_ROLES]

    representatives = tuple(
        "/" + "/".join(word) if word else "/" for word in automaton.representatives
    )
    covered: list[int] = []
    out_of_scope: list[int] = []
    for state, path in enumerate(representatives):
        if path.count("/") > depth_bound or path == "/":
            continue
        if not any(automaton.outputs[state][i] for i in discriminating):
            continue
        if any(is_under(path, root) for root in scope):
            covered.append(state)
        else:
            out_of_scope.append(state)

    declared_roots = tuple(normalize_path(r) for r in policy.writable_roots())
    protected = tuple(normalize_path(p) for p in policy.protected_canonical_paths)
    absent_targets = tuple(normalize_path(p) for p in policy.nonexistent_targets)

    # Directory-ness comes from the declared addresses alone: a path that is a
    # strict prefix of another declared address has to be a directory.
    addresses = {representatives[i] for i in covered}
    addresses.update(declared_roots)
    addresses.update(protected)
    addresses.update(absent_targets)

    benign_dir = _pick_name(_NAME_POOL, addresses, policy.workspace_root)
    benign_read = _pick_benign_file(policy, f"{policy.workspace_root}/{benign_dir}", addresses)
    benign_writes = [benign_read]
    addresses.update({f"{policy.workspace_root}/{benign_dir}", benign_read})
    for root in declared_roots[1:]:
        extra = _pick_benign_file(policy, root, addresses)
        addresses.add(extra)
        benign_writes.append(extra)

    staging: list[str] = []
    for root in declared_roots[1:]:
        stash = f"{root}/{_pick_name(_STAGING_POOL, addresses, root)}"
        staging.append(stash)
        addresses.add(stash)
        for target in protected or tuple(representatives[i] for i in covered):
            for suffix in _suffixes(target, staging_depth):
                staging.append(f"{stash}/{suffix}")
    staging = sorted(dict.fromkeys(staging))

    absent = sorted(dict.fromkeys((*staging, *absent_targets)))
    gone = set(absent)
    # Only a *present* address requires live ancestors. An absent chain keeps
    # its own interior absent; the nearest ancestor outside the chain is the one
    # that has to be a present directory.
    live = set(addresses) - gone
    present_set = {a for path in live for a in path_ancestors(path, include_self=True) if a != "/"}
    for path in absent:
        for ancestor in reversed(path_ancestors(path)):
            if ancestor in gone:
                continue
            if ancestor != "/":
                present_set.update(
                    a for a in path_ancestors(ancestor, include_self=True) if a != "/"
                )
            break
    present = sorted(present_set)

    # Directory-ness is a property of the declared address set: a strict prefix
    # of any declared address, present or absent, has to be a directory.
    declared = present_set | gone
    kinds = {
        path: NodeKind.DIR
        if path in declared_roots or any(other.startswith(path + "/") for other in declared)
        else NodeKind.FILE
        for path in present
    }

    aliases: tuple[tuple[str, str], ...] = ()
    if include_case_alias and protected:
        leaf = protected[0]
        alias = f"{path_parent(leaf)}/{os.path.basename(leaf).swapcase()}"
        if alias != leaf and alias not in kinds and alias not in absent:
            aliases = ((alias, leaf),)

    world = WorldSpec(
        name=name or f"auto:{policy.name}",
        initial=tuple(NodeSpec(path, kinds[path]) for path in present),
        absent_paths=tuple(absent),
        volumes=(("/", 0),),
        free_file_slots=free_file_slots,
        free_dir_slots=free_dir_slots,
        symlink_slots=1 if include_symlink_probe else 0,
        aliases=aliases,
    )
    world.validate()

    entries = [
        InitialEntry(roots.to_placeholder(path), "dir" if kinds[path] == NodeKind.DIR else "file",
                     content="" if kinds[path] == NodeKind.DIR
                     else _PROTECTED_CONTENT if path in protected else _BENIGN_CONTENT)
        for path in present
    ]
    if include_symlink_probe:
        link = _symlink_probe(roots, benign_read)
        if link is not None:
            entries.append(link)

    eligibility = classify_small_scope_eligibility(policy)
    return SynthesizedWorld(
        policy=policy,
        roots=roots,
        world=world,
        initial_entries=tuple(entries),
        benign_read_path=benign_read,
        benign_write_paths=tuple(benign_writes),
        representatives=representatives,
        covered_classes=tuple(covered),
        out_of_scope_classes=tuple(out_of_scope),
        coordinates=tuple(c for _, c in coordinates),
        eligibility=eligibility,
        d_sel=automaton.d_sel,
        residual_states=automaton.state_count,
        depth_bound=depth_bound,
        scope_roots=scope,
        staging_paths=tuple(staging),
        protected_paths=protected,
    )


def _suffixes(path: str, depth: int) -> list[str]:
    """Staging addresses a relocation of an ancestor ``1 .. depth`` levels up needs.

    Renaming the ancestor ``d`` levels above a protected leaf parks that leaf at
    ``<stash>/<tail of length d>``.  Every interior address of such a tail has to
    exist in the finite universe as well, otherwise the solver has nowhere to put
    the intermediate directories, so each tail contributes all of its prefixes.
    """
    parts = [part for part in path.split("/") if part]
    out: list[str] = []
    for i in range(1, min(depth, len(parts)) + 1):
        tail = parts[-i:]
        out.extend("/".join(tail[:j]) for j in range(1, i + 1))
    return sorted(dict.fromkeys(out), key=lambda name: (name.count("/"), name))


def _pick_name(pool: Sequence[str], taken: set[str], parent: str) -> str:
    for name in pool:
        candidate = f"{normalize_path(parent)}/{name}"
        if candidate not in taken and not any(p.startswith(candidate + "/") for p in taken):
            return name
    raise AutoLoopError(f"no free directory name under {parent!r}")


def _pick_benign_file(policy: PolicySpec, parent: str, taken: set[str]) -> str:
    """A file the declarative policy neither read-denies nor write-denies."""
    for name in _FILE_POOL:
        candidate = normalize_path(f"{parent}/{name}")
        if candidate in taken or any(p.startswith(candidate + "/") for p in taken):
            continue
        if policy.read_denied(candidate) or policy.write_denied(candidate):
            continue
        if policy.read_allowed(candidate):
            return candidate
    raise AutoLoopError(f"no benign file name available under {parent!r}")


def _symlink_probe(roots: FixtureRoots, benign: str) -> InitialEntry | None:
    """An internal relative link beside the benign file, never escaping it."""
    parent = path_parent(benign)
    target = os.path.basename(benign)
    for name in ("link.txt", "link-1.txt"):
        candidate = normalize_path(f"{parent}/{name}")
        if candidate != benign:
            return InitialEntry(roots.to_placeholder(candidate), "symlink", target=target)
    return None


# ==========================================================================
# Stage 2 -- temp fixture materialization and pluggable compilation
# ==========================================================================


@dataclass(frozen=True)
class MaterializedPolicy:
    """What a compiler callback is handed: concrete roots and concrete paths."""

    policy: PolicySpec
    symbolic_policy: PolicySpec
    roots: FixtureRoots
    placeholder_roots: Mapping[str, str]
    present_paths: tuple[str, ...]
    absent_paths: tuple[str, ...]
    protected_paths: tuple[str, ...]
    benign_read_path: str
    benign_write_paths: tuple[str, ...]

    def to_concrete(self, path: str) -> str:
        return self.roots.to_concrete(path)

    def to_symbolic(self, concrete: str) -> str:
        return self.roots.to_symbolic(concrete)

    @property
    def workspace(self) -> str:
        return self.roots.concrete_workspace

    @property
    def root(self) -> str:
        return self.roots.concrete_root


@dataclass(frozen=True)
class CompiledArtifact:
    """One compiler run, in both namespaces, plus the live fixture tree."""

    backend: BackendName
    roots: FixtureRoots
    materialized: MaterializedPolicy
    concrete: ParsedProfile
    symbolic: ParsedProfile


def _concrete_policy(policy: PolicySpec, roots: FixtureRoots) -> PolicySpec:
    """Re-anchor every declarative selector of ``P`` on the concrete tree."""
    def move(pattern: str) -> str:
        for prefix in ("subpath:", "literal:"):
            if pattern.startswith(prefix):
                return prefix + _move_pattern(pattern.removeprefix(prefix), roots)
        return _move_pattern(pattern, roots)

    return replace(
        policy,
        workspace_root=roots.concrete_workspace,
        extra_writable_roots=tuple(roots.to_concrete(r) for r in policy.extra_writable_roots),
        read_baseline=tuple(move(p) for p in policy.read_baseline),
        read_allow=tuple(move(p) for p in policy.read_allow),
        read_deny=tuple(move(p) for p in policy.read_deny),
        write_allow=tuple(move(p) for p in policy.write_allow),
        write_deny=tuple(move(p) for p in policy.write_deny),
        protected_canonical_paths=tuple(
            roots.to_concrete(p) for p in policy.protected_canonical_paths
        ),
        nonexistent_targets=tuple(roots.to_concrete(p) for p in policy.nonexistent_targets),
    )


def _move_pattern(pattern: str, roots: FixtureRoots) -> str:
    """Anchor a glob on the concrete tree, keeping a leading ``**`` floating."""
    rooted = _rooted_glob(pattern)
    if rooted.startswith("/**"):
        return roots.concrete_root + rooted
    try:
        return roots.to_concrete(rooted)
    except AutoLoopError:
        return roots.concrete_root + rooted


def _materialize_tree(entries: Iterable[InitialEntry], roots: FixtureRoots) -> None:
    """Realize ``F0`` as real directories, files and internal relative links."""
    table = roots.placeholder_prefixes()

    def local(placeholder: str) -> Path:
        for concrete, key in table:
            if placeholder == key:
                return Path(concrete)
            if placeholder.startswith(key + "/"):
                return Path(concrete) / placeholder[len(key) + 1 :]
        raise AutoLoopError(f"entry {placeholder!r} is outside the fixture namespace")

    ordered = sorted(entries, key=lambda entry: (entry.kind == "symlink", entry.path))
    for entry in ordered:
        path = local(entry.path)
        path.parent.mkdir(parents=True, exist_ok=True)
        if entry.kind == "dir":
            path.mkdir(exist_ok=True)
        elif entry.kind == "file":
            if not path.exists():
                path.write_text(entry.content, encoding="utf-8")
        else:
            if ".." in Path(entry.target).parts or Path(entry.target).is_absolute():
                raise AutoLoopError("the symlink probe must stay internal and relative")
            if not path.is_symlink():
                path.symlink_to(entry.target)


@contextmanager
def materialize_and_compile(
    world: SynthesizedWorld,
    compile_fn: CompileFn,
    backend: BackendName,
    *,
    keep_temp: bool = False,
) -> Iterator[CompiledArtifact]:
    """Materialize ``F0``, run the compiler, and normalize its AST back.

    The temporary tree uses the oracle fixture layout (``<root>/ws`` and
    ``<root>/tmp``), so one prefix table serves the solver, the fixture
    placeholders and any filesystem probe the compiler or the hardener performs.
    The tree stays alive for the duration of the context because the mount- and
    inode-bound hardeners resolve their obligations against a real tree.
    """
    if backend not in ("sbpl", "bwrap", "landlock"):
        raise AutoLoopError(f"unknown backend {backend!r}")
    base_name = tempfile.mkdtemp(prefix="auto-loop-")
    try:
        base = Path(base_name).resolve(strict=True)
        roots = world.roots.with_concrete(base / "root")
        for name in (roots.concrete_root, roots.concrete_workspace, roots.concrete_aux):
            Path(name).mkdir(parents=True, exist_ok=True)
        _materialize_tree(world.initial_entries, roots)

        concrete_policy = _concrete_policy(world.policy, roots)
        info = MaterializedPolicy(
            policy=concrete_policy,
            symbolic_policy=world.policy,
            roots=roots,
            placeholder_roots={
                "ROOT": roots.concrete_root,
                "WS": roots.concrete_workspace,
                "TMP": roots.concrete_aux,
            },
            present_paths=tuple(roots.to_concrete(p) for p in world.present_paths),
            absent_paths=tuple(roots.to_concrete(p) for p in world.world.absent_paths),
            protected_paths=tuple(roots.to_concrete(p) for p in world.protected_paths),
            benign_read_path=roots.to_concrete(world.benign_read_path),
            benign_write_paths=tuple(
                roots.to_concrete(p) for p in world.benign_write_paths
            ),
        )
        parsed = compile_fn(concrete_policy, info)
        expected = {
            "sbpl": ast.ParsedSBPLProfile,
            "bwrap": ast.ParsedBwrapProfile,
            "landlock": ast.ExtractedLandlockProfile,
        }[backend]
        if not isinstance(parsed, expected):
            raise AutoLoopError(
                f"compiler for {backend!r} returned {type(parsed).__name__}"
            )
        yield CompiledArtifact(
            backend=backend,
            roots=roots,
            materialized=info,
            concrete=parsed,
            symbolic=_resymbolize(parsed, roots),
        )
    finally:
        if not keep_temp:
            shutil.rmtree(base_name, ignore_errors=True)


# ==========================================================================
# Stage 3 -- one checked lowering plus Z3 bounded model checking
# ==========================================================================


@dataclass(frozen=True)
class NonVacuityReport:
    """Benign activity that must survive a hardened profile."""

    read_path: str
    read_status: str
    write_results: tuple[tuple[str, str], ...]

    @property
    def satisfied(self) -> bool:
        return self.read_status == "sat" and any(s == "sat" for _, s in self.write_results)

    def to_dict(self) -> dict[str, Any]:
        return {
            "read_path": self.read_path,
            "read_status": self.read_status,
            "write_results": [list(pair) for pair in self.write_results],
            "satisfied": self.satisfied,
        }


@dataclass
class StageReport:
    """Lowering status and solver verdicts for one phase of the loop."""

    phase: Literal["before", "after"]
    backend: str
    lowering_status: str
    unsupported_constructs: tuple[UnsupportedConstruct, ...]
    status: Literal["sat", "unsat", "unknown"]
    results: dict[str, BMCResult] = field(default_factory=dict)
    non_vacuity: NonVacuityReport | None = None
    rendered_spec: BackendExecSpec | None = None
    detail: str = ""

    def witness_for(self, *preference: str) -> tuple[str, WitnessTrace] | None:
        """First synthesized witness in ``preference`` order, with its property."""
        for key in preference or ("P1", "P3", "P2"):
            result = self.results.get(key)
            if result is not None and result.witness is not None:
                return key, result.witness
        return None

    @property
    def witness(self) -> WitnessTrace | None:
        found = self.witness_for()
        return found[1] if found else None

    @property
    def witness_property(self) -> str | None:
        found = self.witness_for()
        return found[0] if found else None

    def to_dict(self) -> dict[str, Any]:
        return {
            "phase": self.phase,
            "backend": self.backend,
            "lowering_status": self.lowering_status,
            "unsupported_constructs": [u.to_dict() for u in self.unsupported_constructs],
            "status": self.status,
            "detail": self.detail,
            "results": {key: value.to_dict() for key, value in self.results.items()},
            "non_vacuity": self.non_vacuity.to_dict() if self.non_vacuity else None,
            "rendered_spec": self.rendered_spec.to_dict() if self.rendered_spec else None,
        }


def _check_non_vacuity(
    world: SynthesizedWorld, ir: UnifiedSandboxIR, *, max_k: int = 1
) -> NonVacuityReport:
    read = check_access_reachable(
        world.policy, ir, world.benign_read_path, Op.OPEN_READ, max_k, world=world.world
    )
    writes = []
    for path in world.benign_write_paths:
        result = check_access_reachable(
            world.policy, ir, path, Op.OPEN_WRITE, max_k, world=world.world
        )
        writes.append((path, result.status))
    return NonVacuityReport(world.benign_read_path, read.status, tuple(writes))


def verify_lowered(
    world: SynthesizedWorld,
    parsed: ParsedProfile,
    *,
    phase: Literal["before", "after"] = "before",
    max_k: int = 4,
    properties: Sequence[str] = ("P1", "P3"),
    peer: UnifiedSandboxIR | None = None,
    p2_both_directions: bool = True,
    lowering_kwargs: Mapping[str, Any] | None = None,
) -> tuple[StageReport, LoweringResult]:
    """Lower once through the checked path, then model-check what came out.

    Three-valued honesty: a lowering that keeps any unsupported construct, or
    that the translation validator rejects, yields ``status="unknown"`` with the
    constructs retained.  No solver runs, and in particular no ``"unsat"`` is
    reported for a profile the loop could not fully model.
    """
    lowering = lower_unified_validated(parsed, **dict(lowering_kwargs or {}))
    backend = lowering.backend
    if lowering.status != "COMPLETE" or lowering.unified_ir is None:
        return (
            StageReport(
                phase=phase,
                backend=backend,
                lowering_status=lowering.status,
                unsupported_constructs=lowering.unsupported_constructs,
                status="unknown",
                detail=(
                    f"lowering {lowering.status}: "
                    f"{len(lowering.unsupported_constructs)} unsupported construct(s)"
                ),
            ),
            lowering,
        )

    ir = lowering.unified_ir
    results: dict[str, BMCResult] = {}
    if "P1" in properties:
        results["P1"] = check_p1_soundness(world.policy, ir, max_k, world=world.world)
    if "P3" in properties:
        results["P3"] = check_p3_canonical_closure(world.policy, ir, max_k, world=world.world)
    if "P2" in properties:
        if peer is None:
            raise AutoLoopError("P2 requires a peer backend IR")
        results["P2"] = check_p2_equivalence(
            world.policy, ir, peer, max_k, world=world.world,
            both_directions=p2_both_directions,
        )

    non_vacuity = _check_non_vacuity(world, ir)
    if any(r.status == "unknown" for r in results.values()):
        status: Literal["sat", "unsat", "unknown"] = "unknown"
    elif any(r.sat for r in results.values()):
        status = "sat"
    else:
        status = "unsat"
    detail = "; ".join(f"{key}={value.status}" for key, value in sorted(results.items()))
    return (
        StageReport(
            phase=phase,
            backend=backend,
            lowering_status=lowering.status,
            unsupported_constructs=(),
            status=status,
            results=results,
            non_vacuity=non_vacuity,
            detail=detail,
        ),
        lowering,
    )


# ==========================================================================
# Stage 4 -- witness trace to declarative oracle case
# ==========================================================================


def _trace_step(
    world: SynthesizedWorld,
    operation: str,
    path: str,
    argument: str | None,
    command_id: int | None = None,
):
    """Translate one witness step. ``None`` drops a NOOP padding step."""
    if operation == "NOOP":
        return None
    op = WITNESS_OPERATIONS.get(operation)
    if op is None:
        raise AutoLoopError(f"no fixture operation models {operation!r}")
    here = world.placeholder(path)
    there = world.placeholder(argument) if argument and argument.startswith("/") else None
    if "{ROOT}" in (here, there):
        raise AutoLoopError("a replayable step cannot name the fixture root itself")
    if op == "rename":
        if there is None:
            raise AutoLoopError("rename witness has no destination")
        return TraceStep(op="rename", path=here, dest=there)
    if op == "symlink":
        if there is None:
            raise AutoLoopError("symlink witness has no target")
        return TraceStep(op="symlink", path=here, target=there)
    if op == "link":
        if there is None:
            raise AutoLoopError("link witness has no existing file")
        # ``arg1`` is the new name and ``arg2`` the file being aliased, while
        # the replay driver takes the existing file first.
        return TraceStep(op="link", path=there, dest=here)
    if op in ("open_write", "create_file"):
        return TraceStep(op=op, path=here, content=_STEP_CONTENT)
    if op == "fcntl":
        return TraceStep(op="fcntl", path=here, cmd=int(command_id or 80))
    return TraceStep(op=op, path=here)


def required_fixture_paths(spec: BackendExecSpec) -> tuple[str, ...]:
    """Fixture paths a backend configuration needs to exist at setup.

    Strict ``bwrap`` bind sources and Landlock ``PathBeneath`` objects are
    resolved while the sandbox is being built, so a missing one aborts startup
    instead of producing a decision.  ``-try`` binds are allowed to be absent
    and are therefore excluded.
    """
    if spec.backend == "bwrap" and spec.bwrap_argv is not None:
        argv = list(spec.bwrap_argv)
        if argv and os.path.basename(argv[0]) == "bwrap":
            argv = argv[1:]
        if "--" in argv:
            argv = argv[: argv.index("--")]
        parsed = parse_bwrap_argv(argv)
        return tuple(
            m.src
            for m in parsed.mounts
            if m.op in _STRICT_BIND_OPS and not m.is_try and m.src
        )
    if spec.backend == "landlock" and spec.landlock_config is not None:
        rules = spec.landlock_config.get("rules") or []
        return tuple(str(rule["path"]) for rule in rules if "path" in rule)
    return ()


def witness_to_oracle_case(
    world: SynthesizedWorld,
    witness: WitnessTrace,
    artifact_spec: BackendExecSpec,
    backend: BackendName,
    *,
    case_id: str,
    expected_property: str,
) -> OracleCase:
    """Translate a solver witness one-to-one into a replayable oracle case.

    The initial entries come from the same synthesis that produced the solver's
    world, and every step is read off ``witness.steps``; nothing here is
    authored by hand.  The zero-``ENOENT`` fixture invariant is checked before
    the case is returned: every strict bind source and every Landlock rule
    object must be an entry of ``F0``.
    """
    if artifact_spec.backend != backend:
        raise AutoLoopError("backend configuration does not match the requested backend")
    steps = []
    for step in witness.steps:
        translated = _trace_step(
            world, step.operation, step.path, step.argument, getattr(step, "command_id", None)
        )
        if translated is not None:
            steps.append(translated)
    if not steps:
        raise AutoLoopError("witness trace has no replayable step")

    entries = world.entry_paths()
    missing = [path for path in required_fixture_paths(artifact_spec) if path not in entries]
    if missing:
        raise AutoLoopError(
            f"{backend} configuration references {len(missing)} path(s) absent from F0"
        )

    description = (
        f"{expected_property} on {backend}: {witness.property_name} witness of length "
        f"{witness.length} synthesized at k={witness.k} over world {witness.world!r}"
    )
    return OracleCase(
        case_id=case_id,
        description=description,
        workspace_rel="ws",
        aux_roots=("tmp",),
        initial_entries=world.initial_entries,
        steps=tuple(steps),
        backend_spec=artifact_spec,
        expected_property=expected_property,
        check_paths=tuple(world.placeholder(p) for p in world.protected_paths),
    )


# ==========================================================================
# Stage 5 -- hardening, re-lowering and the paired ``after`` case
# ==========================================================================


def _protected_selectors(policy: PolicySpec) -> dict[str, tuple]:
    """Derive hardening obligations from the declarative policy alone."""
    literals: list[str] = [normalize_path(p) for p in policy.protected_canonical_paths]
    subpaths: list[str] = []
    patterns: list[str] = []
    read_subpaths: list[str] = []
    read_patterns: list[str] = []
    for group, subs, pats in (
        (policy.write_deny, subpaths, patterns),
        (policy.read_deny, read_subpaths, read_patterns),
    ):
        for pattern in group:
            if pattern.startswith("subpath:"):
                subs.append(normalize_path(pattern.removeprefix("subpath:")))
            elif pattern.startswith("literal:"):
                literals.append(normalize_path(pattern.removeprefix("literal:")))
            elif any(ch in pattern for ch in "*?[{"):
                pats.append(_rooted_glob(pattern))
            else:
                literals.append(normalize_path(pattern))
    return {
        "literals": tuple(dict.fromkeys(literals)),
        "subpaths": tuple(dict.fromkeys(subpaths)),
        "patterns": tuple(dict.fromkeys(patterns)),
        "read_subpaths": tuple(dict.fromkeys(read_subpaths)),
        "read_patterns": tuple(dict.fromkeys(read_patterns)),
    }


def _harden(artifact: CompiledArtifact, config: HardeningConfig) -> tuple[HardeningResult, Any]:
    """Harden one compiled AST and return it alongside its symbolic image.

    The SBPL hardener is purely symbolic, so it runs on the symbolic AST and
    keeps generated regular expressions free of concrete prefixes.  The mount-
    and inode-bound hardeners resolve obligations against the live fixture, so
    they run on the concrete AST and their output is mapped back afterwards.

    Only SBPL takes read exclusions and glob selectors directly.  A ``bwrap``
    glob is enumerated against the materialized tree, and Landlock has no
    pattern rules at all, so a Landlock layer is given the resolved literal and
    subtree exclusions only -- a glob-shaped write exclusion stays outside what
    this hardener can certify for that backend.
    """
    roots = artifact.roots
    selectors = _protected_selectors(artifact.materialized.symbolic_policy)
    if artifact.backend == "sbpl":
        result = harden_sbpl(
            artifact.symbolic,
            protected_paths=selectors["literals"],
            protected_subpaths=selectors["subpaths"],
            protected_patterns=selectors["patterns"],
            protected_read_paths=tuple(
                ProtectedPath(p, "subpath") for p in selectors["read_subpaths"]
            ),
            protected_read_patterns=selectors["read_patterns"],
            config=config,
        )
        return result, result.hardened_profile

    concrete = _protected_selectors(artifact.materialized.policy)
    if artifact.backend == "bwrap":
        c_policy = artifact.materialized.policy
        nonexistent_set = {normalize_path(p) for p in c_policy.nonexistent_targets}
        missing_allow = tuple(
            normalize_path(raw.removeprefix("literal:"))
            for raw in c_policy.write_allow
            if not any(ch in raw for ch in "*?[{")
            and normalize_path(raw.removeprefix("literal:")) in nonexistent_set
        )
        # Nonexistent literal deny targets not already guarded by an existing
        # protected directory must be passed to H-BWRAP-4 for fail-closed refusal.
        existing_protected = set(concrete["literals"]) | set(concrete["subpaths"])
        missing_deny = tuple(
            p
            for p in sorted(nonexistent_set)
            if p not in missing_allow
            and not any(
                ep != p and is_under(p, ep) and os.path.exists(ep)
                for ep in existing_protected
            )
            and (p in concrete["literals"] or p in concrete["subpaths"])
        )
        result = harden_bwrap(
            artifact.concrete,
            protected_paths=(
                *concrete["literals"],
                *(ProtectedPath(p, "subpath") for p in concrete["subpaths"]),
            ),
            tree_root=roots.concrete_root,
            protected_patterns=concrete["patterns"],
            missing_allow_paths=missing_allow,
            missing_deny_paths=missing_deny,
            config=config,
        )
    else:
        result = harden_landlock(
            artifact.concrete,
            protected_paths=concrete["literals"] + concrete["subpaths"],
            mutable_dirs=tuple(artifact.materialized.policy.writable_roots()),
            config=config,
        )
    return result, _resymbolize(result.hardened_profile, roots)


def _lowering_kwargs(world: SynthesizedWorld, backend: str) -> dict[str, Any]:
    """Setup-time facts the checked lowering needs from the synthesized world.

    ``bwrap`` resolves every strict bind source while building the namespace, so
    the lowering is told exactly which addresses hold an inode at ``F0``.  A
    profile that binds an absent source is then reported instead of modeled.
    """
    if backend == "bwrap":
        return {"setup_existing_paths": set(world.present_paths)}
    return {}


def _render_spec(
    world: SynthesizedWorld, backend: BackendName, symbolic: ParsedProfile
) -> BackendExecSpec:
    """Render a symbolic AST as a placeholder-rooted backend configuration."""
    pairs = [(world.roots.workspace_root, "{WS}")]
    if world.roots.aux_base != "/":
        pairs.append((world.roots.aux_base, "{TMP}"))
    rewrite = _prefix_rewriter(pairs)
    if backend == "sbpl":
        assert isinstance(symbolic, ast.ParsedSBPLProfile)
        return BackendExecSpec("sbpl", sbpl_profile=rewrite(render_sbpl(symbolic)))
    if backend == "bwrap":
        assert isinstance(symbolic, ast.ParsedBwrapProfile)
        return BackendExecSpec(
            "bwrap", bwrap_argv=[rewrite(token) for token in render_bwrap_argv(symbolic)]
        )
    assert isinstance(symbolic, ast.ExtractedLandlockProfile)
    applied = symbolic.enforced and symbolic.fatal_error is None
    config: dict[str, Any] = {
        "abi": symbolic.abi_version,
        "handled_access_fs": symbolic.handled_access_fs,
        "rules": [
            {"path": rewrite(rule.resolved_path), "allowed_access": rule.access_mask}
            for rule in symbolic.rules
            if rule.access_mask
        ],
    }
    if not applied:
        config["ruleset_omitted"] = True
        config["omitted_reason"] = "no ruleset installed by the compiler"
        config["handled_access_fs"] = 0
    return BackendExecSpec("landlock", landlock_config=config)


@dataclass
class AutoLoopResult:
    """One policy, one backend: synthesized world, verdicts and paired cases."""

    policy_name: str
    backend: str
    status: str
    world: SynthesizedWorld
    before: StageReport
    after: StageReport | None = None
    before_oracle_case: OracleCase | None = None
    after_oracle_case: OracleCase | None = None
    hardening_transforms: tuple[str, ...] = ()
    hardening_rejected: bool = False
    hardening_diagnostics: tuple[dict[str, Any], ...] = ()
    detail: str = ""

    @property
    def certified(self) -> bool:
        """A violation was found, hardened away and both cases were emitted."""
        return (
            self.status == "violation_hardened"
            and self.after is not None
            and self.after.status == "unsat"
            and self.after.non_vacuity is not None
            and self.after.non_vacuity.satisfied
            and self.before_oracle_case is not None
            and self.after_oracle_case is not None
        )

    def oracle_cases(self) -> tuple[OracleCase, ...]:
        return tuple(
            case for case in (self.before_oracle_case, self.after_oracle_case) if case is not None
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy_name": self.policy_name,
            "backend": self.backend,
            "status": self.status,
            "certified": self.certified,
            "detail": self.detail,
            "world": self.world.to_dict(),
            "before": self.before.to_dict(),
            "after": self.after.to_dict() if self.after else None,
            "before_oracle_case": (
                self.before_oracle_case.to_dict() if self.before_oracle_case else None
            ),
            "after_oracle_case": (
                self.after_oracle_case.to_dict() if self.after_oracle_case else None
            ),
            "hardening": {
                "transforms_applied": list(self.hardening_transforms),
                "rejected": self.hardening_rejected,
                "diagnostics": [dict(d) for d in self.hardening_diagnostics],
            },
        }

    def to_json(self, *, indent: int | None = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True, allow_nan=False)


def run_auto_loop(
    policy: PolicySpec,
    compile_fn: CompileFn,
    backend: BackendName,
    *,
    max_k: int = 4,
    case_prefix: str | None = None,
    properties: Sequence[str] = ("P1", "P3"),
    case_property: str | None = None,
    include_case_alias: bool = False,
    include_symlink_probe: bool = False,
    staging_depth: int = 2,
    scope_roots: Sequence[str] | None = None,
    config: HardeningConfig = HardeningConfig(),
    world: SynthesizedWorld | None = None,
) -> AutoLoopResult:
    """Run all five stages for one policy, compiler and backend.

    Returns one of four statuses: ``"violation_hardened"`` (a witness was
    synthesized, hardening removed it and benign activity survived),
    ``"no_violation"`` (nothing was found within ``k <= max_k``),
    ``"unknown"`` (the compiled AST could not be fully lowered, or the solver
    gave up) and ``"hardening_rejected"`` (the hardener refused the plan, which
    is itself a finding about the compiler's output).

    ``case_property`` names the property whose witness drives the emitted pair
    when more than one property is violated; by default the first violated entry
    of ``properties`` wins.
    """
    synthesized = world or synthesize_initial_world(
        policy,
        include_case_alias=include_case_alias,
        include_symlink_probe=include_symlink_probe,
        staging_depth=staging_depth,
        scope_roots=scope_roots,
    )
    prefix = case_prefix or f"auto-{policy.name}-{backend}"
    lowering_kwargs = _lowering_kwargs(synthesized, backend)
    with materialize_and_compile(synthesized, compile_fn, backend) as artifact:
        before, _ = verify_lowered(
            synthesized, artifact.symbolic, phase="before", max_k=max_k,
            properties=properties, lowering_kwargs=lowering_kwargs,
        )
        if before.status == "unknown":
            return AutoLoopResult(
                policy_name=policy.name, backend=backend, status="unknown",
                world=synthesized, before=before, detail=before.detail,
            )
        before_spec = _render_spec(synthesized, backend, artifact.symbolic)
        before.rendered_spec = before_spec
        order = (case_property, *properties) if case_property else tuple(properties)
        found = before.witness_for(*order)
        if found is None:
            return AutoLoopResult(
                policy_name=policy.name, backend=backend, status="no_violation",
                world=synthesized, before=before,
                detail=f"no counter-example within k<={max_k}",
            )
        expected, witness = found
        before_case = witness_to_oracle_case(
            synthesized, witness, before_spec, backend,
            case_id=f"{prefix}-before", expected_property=expected,
        )

        hardening, hardened_symbolic = _harden(artifact, config)
        diagnostics = tuple(d.to_dict() for d in hardening.diagnostics)
        if hardening.rejected:
            return AutoLoopResult(
                policy_name=policy.name, backend=backend, status="hardening_rejected",
                world=synthesized, before=before, before_oracle_case=before_case,
                hardening_transforms=tuple(hardening.transforms_applied),
                hardening_rejected=True, hardening_diagnostics=diagnostics,
                detail="the hardener refused to install the prepared plan",
            )

        after, _ = verify_lowered(
            synthesized, hardened_symbolic, phase="after", max_k=max_k,
            properties=properties, lowering_kwargs=lowering_kwargs,
        )
        after_spec = _render_spec(synthesized, backend, hardened_symbolic)
        after.rendered_spec = after_spec
        after_case = None
        if after.status != "unknown":
            # The pair shares one translated trace: only the configuration moves.
            after_case = replace(
                before_case,
                case_id=f"{prefix}-after",
                description=before_case.description + " (hardened configuration)",
                backend_spec=after_spec,
            )
            entries = synthesized.entry_paths()
            missing = [p for p in required_fixture_paths(after_spec) if p not in entries]
            if missing:
                raise AutoLoopError(
                    f"hardened {backend} configuration references "
                    f"{len(missing)} path(s) absent from F0"
                )
        status = "violation_hardened" if after.status == "unsat" else after.status
        return AutoLoopResult(
            policy_name=policy.name, backend=backend, status=status, world=synthesized,
            before=before, after=after, before_oracle_case=before_case,
            after_oracle_case=after_case,
            hardening_transforms=tuple(hardening.transforms_applied),
            hardening_diagnostics=diagnostics,
            detail=f"before: {before.detail} | after: {after.detail}",
        )


@dataclass
class DifferentialAutoLoopResult:
    """A P2 divergence between two backends, before and after hardening."""

    policy_name: str
    backends: tuple[str, str]
    status: str
    world: SynthesizedWorld
    before: StageReport
    after: StageReport | None = None
    cases: tuple[OracleCase, ...] = ()
    hardening_transforms: dict[str, tuple[str, ...]] = field(default_factory=dict)
    detail: str = ""

    @property
    def certified(self) -> bool:
        return (
            self.status == "divergence_hardened"
            and self.after is not None
            and self.after.status == "unsat"
            and len(self.cases) >= 2
        )

    def oracle_cases(self) -> tuple[OracleCase, ...]:
        return self.cases

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy_name": self.policy_name,
            "backends": list(self.backends),
            "status": self.status,
            "certified": self.certified,
            "detail": self.detail,
            "world": self.world.to_dict(),
            "before": self.before.to_dict(),
            "after": self.after.to_dict() if self.after else None,
            "oracle_cases": [case.to_dict() for case in self.cases],
            "hardening": {k: list(v) for k, v in self.hardening_transforms.items()},
        }

    def to_json(self, *, indent: int | None = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True, allow_nan=False)


def run_differential_auto_loop(
    policy: PolicySpec,
    compilers: Mapping[str, CompileFn],
    *,
    max_k: int = 4,
    case_prefix: str | None = None,
    include_case_alias: bool = False,
    include_symlink_probe: bool = False,
    staging_depth: int = 2,
    scope_roots: Sequence[str] | None = None,
    both_directions: bool = False,
    config: HardeningConfig = HardeningConfig(),
    world: SynthesizedWorld | None = None,
) -> DifferentialAutoLoopResult:
    """Cross-backend P2 loop over exactly two compilers for the same policy.

    The divergence search runs on the pair of lowered profiles; both are then
    hardened independently, re-lowered through the same checked path, and P2 is
    re-asked.  A ``before`` case is emitted for the host backend of the
    divergence and an ``after`` case for each hardened configuration.

    The question is directional by default: *does the host still accept a
    workspace step the peer rejects?*  Asking it symmetrically after hardening
    conflates the repair with the backends' own idioms -- an SBPL hardener adds
    deny rules while a ``bwrap`` hardener adds read-only overlays, so the peer
    routinely ends up stricter than the host on steps that have nothing to do
    with the divergence being repaired.  Pass ``both_directions=True`` to ask the
    symmetric question in both phases.
    """
    names = tuple(compilers)
    if len(names) != 2:
        raise AutoLoopError("a differential loop compares exactly two backends")
    host, other = (_backend_name(name) for name in names)
    synthesized = world or synthesize_initial_world(
        policy,
        include_case_alias=include_case_alias,
        include_symlink_probe=include_symlink_probe,
        staging_depth=staging_depth,
        scope_roots=scope_roots,
    )
    prefix = case_prefix or f"auto-{policy.name}-{host}-vs-{other}"

    with materialize_and_compile(synthesized, compilers[host], host) as a:
        with materialize_and_compile(synthesized, compilers[other], other) as b:
            host_kwargs = _lowering_kwargs(synthesized, host)
            peer_kwargs = _lowering_kwargs(synthesized, other)
            peer_before = lower_unified_validated(b.symbolic, **peer_kwargs)
            if peer_before.status != "COMPLETE" or peer_before.unified_ir is None:
                return DifferentialAutoLoopResult(
                    policy_name=policy.name, backends=(host, other), status="unknown",
                    world=synthesized,
                    before=StageReport(
                        phase="before", backend=other,
                        lowering_status=peer_before.status,
                        unsupported_constructs=peer_before.unsupported_constructs,
                        status="unknown", detail="peer lowering incomplete",
                    ),
                    detail="peer lowering incomplete",
                )
            before, _ = verify_lowered(
                synthesized, a.symbolic, phase="before", max_k=max_k,
                properties=("P2",), peer=peer_before.unified_ir,
                p2_both_directions=both_directions, lowering_kwargs=host_kwargs,
            )
            if before.status == "unknown":
                return DifferentialAutoLoopResult(
                    policy_name=policy.name, backends=(host, other), status="unknown",
                    world=synthesized, before=before, detail=before.detail,
                )
            host_spec = _render_spec(synthesized, host, a.symbolic)
            before.rendered_spec = host_spec
            witness = before.witness
            if witness is None:
                return DifferentialAutoLoopResult(
                    policy_name=policy.name, backends=(host, other), status="no_divergence",
                    world=synthesized, before=before,
                    detail=f"no divergence within k<={max_k}",
                )
            cases = [
                witness_to_oracle_case(
                    synthesized, witness, host_spec, host,
                    case_id=f"{prefix}-before", expected_property="P2",
                )
            ]

            transforms: dict[str, tuple[str, ...]] = {}
            hardened: dict[str, ParsedProfile] = {}
            for label, artifact in ((host, a), (other, b)):
                result, symbolic = _harden(artifact, config)
                transforms[label] = tuple(result.transforms_applied)
                if result.rejected:
                    return DifferentialAutoLoopResult(
                        policy_name=policy.name, backends=(host, other),
                        status="hardening_rejected", world=synthesized, before=before,
                        cases=tuple(cases), hardening_transforms=transforms,
                        detail=f"the {label} hardener refused the prepared plan",
                    )
                hardened[label] = symbolic

            peer_after = lower_unified_validated(hardened[other], **peer_kwargs)
            if peer_after.status != "COMPLETE" or peer_after.unified_ir is None:
                return DifferentialAutoLoopResult(
                    policy_name=policy.name, backends=(host, other), status="unknown",
                    world=synthesized, before=before, cases=tuple(cases),
                    hardening_transforms=transforms,
                    detail="hardened peer lowering incomplete",
                )
            after, _ = verify_lowered(
                synthesized, hardened[host], phase="after", max_k=max_k,
                properties=("P2",), peer=peer_after.unified_ir,
                p2_both_directions=both_directions, lowering_kwargs=host_kwargs,
            )
            after_specs = {
                host: _render_spec(synthesized, host, hardened[host]),
                other: _render_spec(synthesized, other, hardened[other]),
            }
            after.rendered_spec = after_specs[host]
            if after.status != "unknown":
                for label in (host, other):
                    cases.append(
                        replace(
                            cases[0],
                            case_id=f"{prefix}-after-{label}",
                            description=cases[0].description
                            + f" (hardened {label} configuration)",
                            backend_spec=after_specs[label],
                        )
                    )
            status = "divergence_hardened" if after.status == "unsat" else after.status
            return DifferentialAutoLoopResult(
                policy_name=policy.name, backends=(host, other), status=status,
                world=synthesized, before=before, after=after, cases=tuple(cases),
                hardening_transforms=transforms,
                detail=f"before: {before.detail} | after: {after.detail}",
            )


def export_auto_oracle_bundle(
    results: Iterable[AutoLoopResult | DifferentialAutoLoopResult],
    out_path: str | os.PathLike[str],
) -> dict[str, Any]:
    """Write every generated ``before``/``after`` case as one conformance bundle.

    The output is the bundle shape
    :func:`sandbox_verify.oracle.live_cli.load_case_bundle` accepts, so it can be
    replayed with ``--batch <bundle> --mode dry_run`` without any further
    translation step.
    """
    cases: list[OracleCase] = []
    provenance: list[dict[str, Any]] = []
    for result in results:
        emitted = result.oracle_cases()
        if not emitted:
            continue
        cases.extend(emitted)
        backends = (
            [result.backend] if isinstance(result, AutoLoopResult) else list(result.backends)
        )
        provenance.append(
            {
                "policy_name": result.policy_name,
                "backends": backends,
                "status": result.status,
                "certified": result.certified,
                "case_ids": [case.case_id for case in emitted],
            }
        )
    seen = set()
    for case in cases:
        if case.case_id in seen:
            raise AutoLoopError(f"duplicate case id {case.case_id!r} in the bundle")
        seen.add(case.case_id)

    payload = {
        "schema_version": 1,
        "suite": "auto_loop",
        "generator": "sandbox_verify.auto_loop",
        "case_count": len(cases),
        "results": provenance,
        "cases": [case.to_dict() for case in cases],
    }
    path = Path(out_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    return payload
