"""End-to-end automated 4-agent extractor -> Z3 BMC discovery & hardening pipeline.

Bridges the real compiler extractors in :mod:`sandbox_verify.extractors`
(``sandbox-runtime``, ``gemini-cli``, ``codex``, ``openshell``) into the unified
verifier IR (:mod:`sandbox_verify.ir`) and bounded model checker
(:mod:`sandbox_verify.verifier`), computes exact Myhill-Nerode residual depths
``D_sel(P)`` via :mod:`sandbox_verify.completeness.residuals`, synthesizes
concrete multi-step witnesses via Z3 (zero hardcoded witnesses), applies the
defensive hardeners in :mod:`sandbox_verify.harden`, re-lowers the hardened
ASTs to certify UNSAT (``k <= 4``) + benign non-vacuity SAT, and cross-checks
hardening against the independent AST verifier :mod:`sandbox_verify.smt_verify`.

Strictly static / formal verification: never invokes ``/usr/bin/sandbox-exec``,
``bwrap``, ``ssh``, or external hosts.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import tempfile
from typing import Any, Iterable, Sequence

import z3

from sandbox_verify.completeness.residuals import (
    Glob as ResidualGlob,
    Literal as ResidualLiteral,
    ResidualAutomaton,
    Selector as ResidualSelector,
    Subpath as ResidualSubpath,
)
from sandbox_verify.eval.parser_bench import VerificationMetricRow
from sandbox_verify.extractors.ast_types import (
    AccessFs,
    BwrapMountOp,
    ExtractedLandlockProfile,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter as ASTSBPLFilter,
    SBPLRule as ASTSBPLRule,
    TargetExtractionResult,
)
from sandbox_verify.extractors.codex import (
    CodexPolicyConfig,
    CodexWritableRootConfig,
    extract_codex_linux,
    extract_codex_macos,
)
from sandbox_verify.extractors.gemini_cli import (
    GeminiCLIConfig,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from sandbox_verify.extractors.openshell import (
    OpenShellPolicyConfig,
    extract_openshell_landlock,
)
from sandbox_verify.extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)
from sandbox_verify.extractors.sbpl_parser import parse_sbpl
from sandbox_verify.harden import (
    ProtectedPath,
    harden_bwrap,
    harden_landlock,
    harden_sbpl,
    render_sbpl,
)
from sandbox_verify.ir.bwrap import (
    BwrapAccess,
    BwrapMount,
    BwrapProfile,
    MountKind,
)
from sandbox_verify.ir.landlock import LandlockProfile, LandlockRule
from sandbox_verify.ir.policy import (
    PolicySpec,
    expand_braces,
    is_under,
    normalize_path,
    path_ancestors,
)
from sandbox_verify.ir.sbpl import (
    ALLOW,
    DENY,
    OPERATION_PARENT,
    AnyFilter,
    FcntlCommandFilter,
    Filter,
    LiteralFilter,
    Operation,
    RegexFilter,
    RequireAll,
    RequireAny,
    RequireNot,
    SBPLProfile,
    SBPLRule,
    SubpathFilter,
    VnodeType,
    VnodeTypeFilter,
)
from sandbox_verify.ir.unified import Backend, UnifiedSandboxIR
from sandbox_verify.smt_verify.bwrap_z3 import (
    verify_bwrap_non_vacuity,
    verify_bwrap_p1,
)
from sandbox_verify.smt_verify.hardening_proofs import verify_no_new_grants
from sandbox_verify.smt_verify.landlock_z3 import (
    verify_landlock_non_vacuity,
    verify_landlock_p1,
)
from sandbox_verify.smt_verify.model import SymbolicFsSpec
from sandbox_verify.smt_verify.sbpl_z3 import (
    verify_sbpl_non_vacuity,
    verify_sbpl_p1,
    verify_sbpl_p3,
)
from sandbox_verify.verifier.bmc import BMCResult
from sandbox_verify.verifier.filesystem import NodeKind, NodeSpec, WorldSpec
from sandbox_verify.verifier.properties import (
    check_access_reachable,
    check_p1_soundness,
    check_p2_equivalence,
    check_p3_canonical_closure,
)
from sandbox_verify.verifier.semantics import Op

__all__ = [
    "LoweredBwrapProfile",
    "lower_sbpl_ast_to_ir",
    "lower_bwrap_ast_to_ir",
    "lower_landlock_ast_to_ir",
    "lower_extraction_to_unified_ir",
    "compute_d_sel",
    "policy_to_residual_selectors",
    "E2ECaseResult",
    "E2EDiscoveryReport",
    "to_verification_metric_rows",
    "run_case_srt1",
    "run_case_srt2",
    "run_case_srt3",
    "run_case_srt5",
    "run_case_gem1",
    "run_case_gem10",
    "run_case_gem2",
    "run_case_gem3",
    "run_case_gem4",
    "run_case_gem5",
    "run_case_gem6",
    "run_case_cdx1_brace_control",
    "run_case_cdx1",
    "run_case_cdx2",
    "run_case_cdx5",
    "run_case_osh2",
    "run_case_osh1",
    "run_case_falsified1",
    "run_e2e_discovery_suite",
    "main",
]

REPORT_SCHEMA_VERSION = "1.0"

# macOS Seatbelt fcntl commands that mutate files through O_RDONLY descriptors
# even under `(deny default)` unless explicitly denied (see Codex seatbelt.rs).
MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS: tuple[int, ...] = (80, 110)

_VNODE_ALIASES: dict[str, str] = {
    "DIRECTORY": VnodeType.DIRECTORY,
    "REGULAR-FILE": VnodeType.REGULAR_FILE,
    "REGULAR": VnodeType.REGULAR_FILE,
    "FILE": VnodeType.REGULAR_FILE,
    "SYMLINK": VnodeType.SYMLINK,
    "SYMBOLIC-LINK": VnodeType.SYMLINK,
}

_SMT_SUPPORTED_VNODES: frozenset[str] = frozenset(_VNODE_ALIASES)

_BWRAP_OP_TO_KIND: dict[str, str] = {
    "--ro-bind": MountKind.RO_BIND,
    "--bind": MountKind.BIND,
    "--dev-bind": MountKind.DEV_BIND,
    "--ro-bind-try": MountKind.RO_BIND_TRY,
    "--bind-try": MountKind.BIND_TRY,
    "--dev-bind-try": MountKind.BIND_TRY,
    "--ro-bind-data": MountKind.RO_BIND,
    "--ro-bind-fd": MountKind.RO_BIND,
    "--bind-data": MountKind.BIND,
    "--bind-fd": MountKind.BIND,
    "--tmpfs": MountKind.TMPFS,
    "--remount-ro": MountKind.REMOUNT_RO,
    "--symlink": MountKind.SYMLINK,
    "--dev": MountKind.DEV,
    "--dir": MountKind.DIR,
}

_BWRAP_MASK_OPS: frozenset[str] = frozenset({"--ro-bind-data", "--ro-bind-fd"})


# ==========================================================================
# 1. Real Extractor AST -> Unified Verifier IR Lowering Bridge
# ==========================================================================


def _resolve_filter_values(flt: ASTSBPLFilter, params: dict[str, str]) -> list[str]:
    if flt.param_name is not None:
        if flt.param_name not in params:
            return []
        return [params[flt.param_name]]
    if flt.values:
        return list(flt.values)
    if flt.value is not None:
        return [flt.value]
    return []


def _lower_sbpl_filter(flt: ASTSBPLFilter, params: dict[str, str]) -> Filter | None:
    """Lower one extractor ``SBPLFilter`` into an IR ``Filter``.

    Returns ``None`` when the predicate is unsatisfiable in the standard
    sandbox environment (for example an ungranted ``(extension ...)`` or an
    unresolved parameter reference).
    """
    kind = flt.kind

    if kind == "require-all":
        children: list[Filter] = []
        for child in flt.children:
            lowered = _lower_sbpl_filter(child, params)
            if lowered is None:
                return None
            if not isinstance(lowered, AnyFilter):
                children.append(lowered)
        if not children:
            return AnyFilter()
        return children[0] if len(children) == 1 else RequireAll(tuple(children))

    if kind == "require-any":
        children = []
        for child in flt.children:
            lowered = _lower_sbpl_filter(child, params)
            if lowered is None:
                continue
            if isinstance(lowered, AnyFilter):
                return AnyFilter()
            children.append(lowered)
        if not children:
            return None
        return children[0] if len(children) == 1 else RequireAny(tuple(children))

    if kind == "require-not":
        if not flt.children:
            return None
        if len(flt.children) == 1:
            inner = _lower_sbpl_filter(flt.children[0], params)
        else:
            inner = _lower_sbpl_filter(
                ASTSBPLFilter(kind="require-all", children=list(flt.children)),
                params,
            )
        if inner is None:
            return AnyFilter()
        if isinstance(inner, AnyFilter):
            return None
        return RequireNot(inner)

    vals = _resolve_filter_values(flt, params)
    if not vals:
        return None

    if kind in ("literal", "path"):
        nodes = [LiteralFilter(normalize_path(v)) for v in vals]
        return nodes[0] if len(nodes) == 1 else RequireAny(tuple(nodes))

    if kind == "subpath":
        nodes = [SubpathFilter(normalize_path(v)) for v in vals]
        return nodes[0] if len(nodes) == 1 else RequireAny(tuple(nodes))

    if kind == "path-ancestors":
        anc_nodes: list[Filter] = []
        seen: set[str] = set()
        for v in vals:
            for anc in path_ancestors(normalize_path(v), include_self=True):
                if anc not in seen:
                    seen.add(anc)
                    anc_nodes.append(LiteralFilter(anc))
        if not anc_nodes:
            return None
        return anc_nodes[0] if len(anc_nodes) == 1 else RequireAny(tuple(anc_nodes))

    if kind == "regex":
        valid: list[Filter] = []
        for pat in vals:
            try:
                re.compile(pat)
            except re.error:
                continue
            valid.append(RegexFilter(pat))
        if not valid:
            return None
        return valid[0] if len(valid) == 1 else RequireAny(tuple(valid))

    if kind == "vnode-type":
        vnodes = [VnodeTypeFilter(_VNODE_ALIASES.get(v, v)) for v in vals]
        return vnodes[0] if len(vnodes) == 1 else RequireAny(tuple(vnodes))

    if kind == "fcntl-command":
        cmds: list[int] = []
        for raw_cmd in vals:
            try:
                cmds.append(int(raw_cmd))
            except ValueError:
                continue
        if not cmds:
            return None
        return FcntlCommandFilter(tuple(cmds))

    # Non-filesystem / ungranted predicates (extension, global-name, target, etc.)
    return None


def lower_sbpl_ast_to_ir(
    parsed: ParsedSBPLProfile,
    *,
    canonical_case: bool = True,
    canonical_nodes: Iterable[str] = (),
    name: str = "sbpl-lowered",
    notes: str = "",
    model_macos_fcntl_default: bool = True,
) -> SBPLProfile:
    """Faithfully lower a real ``ParsedSBPLProfile`` AST into ``ir.sbpl.SBPLProfile``.

    Preserves exact rule order (last-match-wins), operation specificity over
    ``OPERATION_PARENT``, boolean filter combinators, ``vnode-type`` and
    ``fcntl-command`` predicates, and APFS canonical vnode-case normalization.
    When ``model_macos_fcntl_default`` is enabled, models macOS Seatbelt's
    documented behavior where ``F_MAKECOMPRESSED`` (80) and
    ``F_TRANSFEREXTENTS`` (110) remain permitted under ``(deny default)`` unless
    an explicit ``(deny system-fcntl ...)`` rule overrides them.
    """
    ir_rules: list[SBPLRule] = []
    params = dict(parsed.params)
    saw_default_rule = False
    inserted_fcntl_baseline = False

    def maybe_add_fcntl_baseline(default_decision: str) -> None:
        nonlocal inserted_fcntl_baseline
        if (
            model_macos_fcntl_default
            and default_decision == DENY
            and not inserted_fcntl_baseline
        ):
            ir_rules.append(
                SBPLRule(
                    decision=ALLOW,
                    operation=Operation.SYSTEM_FCNTL,
                    filter=FcntlCommandFilter(MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS),
                    comment=(
                        "macOS Seatbelt kernel default: fcntl 80/110 bypass "
                        "deny-default unless explicitly denied"
                    ),
                )
            )
            inserted_fcntl_baseline = True

    for rule in parsed.rules:
        if rule.condition is not None:
            continue
        if rule.action not in (ALLOW, DENY):
            continue
        relevant_ops = [op for op in rule.operations if op in OPERATION_PARENT]
        if not relevant_ops:
            continue

        if not rule.filters:
            ir_filter: Filter = AnyFilter()
        else:
            lowered_parts: list[Filter] = []
            always_true = False
            for flt in rule.filters:
                lf = _lower_sbpl_filter(flt, params)
                if lf is None:
                    continue
                if isinstance(lf, AnyFilter):
                    always_true = True
                    break
                lowered_parts.append(lf)
            if always_true:
                ir_filter = AnyFilter()
            elif not lowered_parts:
                # All disjunctive filters in this rule are unsatisfiable -> dead rule.
                continue
            elif len(lowered_parts) == 1:
                ir_filter = lowered_parts[0]
            else:
                ir_filter = RequireAny(tuple(lowered_parts))

        for op in relevant_ops:
            ir_rules.append(
                SBPLRule(
                    decision=rule.action,
                    operation=op,
                    filter=ir_filter,
                    comment=f"ast-order:{rule.order}",
                )
            )
            if op == Operation.DEFAULT:
                saw_default_rule = True
                maybe_add_fcntl_baseline(rule.action)

    if not saw_default_rule:
        default_dec = ALLOW if parsed.default_action == ALLOW else DENY
        prefix = [SBPLRule(default_dec, Operation.DEFAULT, AnyFilter(), "implicit default")]
        if model_macos_fcntl_default and default_dec == DENY:
            prefix.append(
                SBPLRule(
                    decision=ALLOW,
                    operation=Operation.SYSTEM_FCNTL,
                    filter=FcntlCommandFilter(MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS),
                    comment="macOS Seatbelt kernel default: fcntl 80/110",
                )
            )
        ir_rules = prefix + ir_rules

    return SBPLProfile(
        rules=tuple(ir_rules),
        case_insensitive_fs=canonical_case,
        canonical_nodes=tuple(normalize_path(n) for n in canonical_nodes),
        name=name,
        notes=notes,
    )


class LoweredBwrapProfile(BwrapProfile):
    """``BwrapProfile`` preserving host read-mask semantics for substitute/tmpfs masks.

    In Linux ``bwrap``, overmounting a host path ``dest`` with a substitute
    source (``--ro-bind /dev/null <dest>``, ``--bind <maskfile> <dest>``,
    ``--ro-bind-data /dev/null <dest>``) or an empty ``--tmpfs <dest>`` hides
    the original host file's content from reads, even though ``dest`` remains
    present in the namespace. Writable mounts (such as ``--bind <maskfile>``)
    still permit ``WRITE`` (exposing GEM-4), while ``--ro-bind`` rejects writes
    with ``EROFS``.
    """

    @staticmethod
    def _is_host_read_masked(mount: BwrapMount) -> bool:
        if mount.origin.startswith("mask:"):
            return True
        if mount.kind == MountKind.TMPFS:
            return True
        if mount.kind == MountKind.REMOUNT_RO and mount.source is None:
            return True
        if mount.source is not None:
            return normalize_path(mount.source) != normalize_path(mount.dest)
        return False

    def explain(self, path: str, access: str) -> tuple[bool, str]:
        if access == BwrapAccess.READ:
            norm = normalize_path(path)
            mount = self.governing_mount(norm)
            if mount is None:
                return False, f"ENOENT: nothing mounted over {norm}"
            if self._is_host_read_masked(mount):
                src_label = mount.source or "tmpfs"
                return (
                    False,
                    f"MASKED: --{mount.kind} {src_label} -> {mount.dest} hides host {norm}",
                )
        return super().explain(path, access)


def lower_bwrap_ast_to_ir(
    parsed: ParsedBwrapProfile,
    *,
    setup_existing_paths: set[str] | None = None,
    enumeration_depth_limit: int | None = None,
    sorted_by_destination_length: bool = False,
    name: str = "bwrap-lowered",
    notes: str = "",
) -> BwrapProfile:
    """Faithfully lower a real ``ParsedBwrapProfile`` AST into ``ir.bwrap.BwrapProfile``.

    Preserves exact mount sequence order (``--ro-bind``, ``--bind``,
    ``--dev-bind``, ``--*-try``, ``--ro-bind-data``, ``--tmpfs``,
    ``--remount-ro``, ``--symlink``, ``--dev``, ``--dir``), setup-time existence
    checks when ``setup_existing_paths`` is provided, and host read-masking for
    substitute sources and empty ``tmpfs`` overlays.
    """
    existing_norm: set[str] | None = None
    if setup_existing_paths is not None:
        existing_norm = {normalize_path(p) for p in setup_existing_paths} | {
            "/",
            "/dev/null",
        }

    mounts: list[BwrapMount] = []
    for m in sorted(parsed.mounts, key=lambda op: op.order):
        kind = _BWRAP_OP_TO_KIND.get(m.op)
        if kind is None:
            # Skip non-VFS-mount metadata ops such as --proc, --mqueue, --chmod, --file
            continue

        dest = normalize_path(m.dest)
        if kind == MountKind.SYMLINK:
            mounts.append(
                BwrapMount(
                    kind=kind,
                    dest=dest,
                    source=None,
                    source_exists_at_setup=True,
                    symlink_target=m.src,
                    origin=f"ast-order:{m.order}:{m.op}",
                )
            )
            continue

        if kind in (MountKind.TMPFS, MountKind.DEV, MountKind.DIR, MountKind.REMOUNT_RO):
            origin = (
                f"mask:tmpfs-perms-{m.perms}"
                if kind == MountKind.TMPFS and m.perms == "000"
                else f"ast-order:{m.order}:{m.op}"
            )
            mounts.append(
                BwrapMount(
                    kind=kind,
                    dest=dest,
                    source=None,
                    source_exists_at_setup=True,
                    origin=origin,
                )
            )
            continue

        src = normalize_path(m.src) if m.src is not None else dest
        exists = True if existing_norm is None else (src in existing_norm)
        is_mask = m.op in _BWRAP_MASK_OPS or m.perms == "000" or src != dest
        origin_prefix = "mask:" if is_mask else "bind:"
        mounts.append(
            BwrapMount(
                kind=kind,
                dest=dest,
                source=src,
                source_exists_at_setup=exists,
                origin=f"{origin_prefix}{m.op}@{m.order}",
            )
        )

    return LoweredBwrapProfile(
        mounts=tuple(mounts),
        enumeration_depth_limit=enumeration_depth_limit,
        sorted_by_destination_length=sorted_by_destination_length,
        name=name,
        notes=notes,
    )


def lower_landlock_ast_to_ir(
    extracted: ExtractedLandlockProfile,
    *,
    name: str = "landlock-lowered",
    notes: str = "",
) -> LandlockProfile:
    """Faithfully lower an ``ExtractedLandlockProfile`` into ``ir.landlock.LandlockProfile``.

    Models three exact kernel/compiler cases:
    1. **Fail-open empty ruleset** (``enforced=False`` and ``fatal_error is None``,
       e.g., OpenShell returning ``Ok(None)`` on empty ``filesystem_policy: {}``):
       ``handled_access_fs = 0``, ``rules = ()``, ``unhandled_refer_mode = "unrestricted"``.
    2. **Fail-closed preparation abort** (``enforced=False`` and ``fatal_error`` set):
       ``handled_access_fs = AccessFs.from_all(abi)``, ``rules = ()``,
       ``unhandled_refer_mode = "exdev"`` (zero access permitted).
    3. **Enforced single Landlock layer** (``enforced=True``): computes cumulative
       single-layer monotonic union masks across covering ancestor directory
       rules (matching Linux kernel Landlock additive bitwise-OR inheritance)
       and records ``skipped_paths`` as ``exists_at_setup=False`` dropped rules.
    """
    abi = extracted.abi_version
    if not extracted.enforced:
        if extracted.fatal_error is None:
            # OpenShell Ok(None) fail-open: no Landlock ruleset applied!
            return LandlockProfile(
                abi_version=abi,
                handled_access_fs=0,
                rules=(),
                unhandled_refer_mode="unrestricted",
                name=name,
                notes=notes or "fail-open: ruleset_applied=False (Ok(None))",
            )
        # Preparation failed closed: no workload execution permitted.
        return LandlockProfile(
            abi_version=abi,
            handled_access_fs=int(AccessFs.from_all(abi)),
            rules=(),
            unhandled_refer_mode="exdev",
            name=name,
            notes=notes or f"fail-closed: {extracted.fatal_error}",
        )

    handled = int(extracted.handled_access_fs)
    supported_file_bits = int(AccessFs.from_file(abi))

    # Deduplicate raw installed rules by resolved path (additive union).
    raw_by_path: dict[str, tuple[int, str, str]] = {}
    for r in extracted.rules:
        rp = normalize_path(r.resolved_path)
        prev_mask, prev_kind, prev_mode = raw_by_path.get(rp, (0, r.target_kind, r.mode))
        kind = "directory" if "directory" in (prev_kind, r.target_kind) else r.target_kind
        raw_by_path[rp] = (prev_mask | (int(r.access_mask) & handled), kind, prev_mode)

    # Single-layer Landlock is monotonically additive along the dentry chain:
    # any directory rule's rights propagate bitwise-OR to every descendant rule.
    dir_rules = [
        (rp, mask) for rp, (mask, kind, _) in raw_by_path.items() if kind == "directory"
    ]
    ir_rules: list[LandlockRule] = []
    for rp, (own_mask, kind, mode) in sorted(raw_by_path.items()):
        union_mask = own_mask
        for anc_path, anc_mask in dir_rules:
            if is_under(rp, anc_path):
                union_mask |= anc_mask
        if kind != "directory":
            union_mask &= supported_file_bits
        union_mask &= handled
        ir_rules.append(
            LandlockRule(
                path=rp,
                access_mask=union_mask,
                exists_at_setup=True,
                origin=f"{mode}:{kind}",
            )
        )

    for skipped in extracted.skipped_paths:
        sp = normalize_path(skipped.configured_path)
        if sp not in raw_by_path:
            ir_rules.append(
                LandlockRule(
                    path=sp,
                    access_mask=0,
                    exists_at_setup=False,
                    origin=f"skipped:{skipped.mode}:{skipped.reason}",
                )
            )

    return LandlockProfile(
        abi_version=abi,
        handled_access_fs=handled,
        rules=tuple(ir_rules),
        unhandled_refer_mode="exdev" if abi >= 2 else "unrestricted",
        name=name,
        notes=notes,
    )


def lower_extraction_to_unified_ir(
    result: TargetExtractionResult,
    *,
    policy: PolicySpec | None = None,
    canonical_case: bool = True,
    canonical_nodes: Iterable[str] = (),
    setup_existing_paths: set[str] | None = None,
    name: str | None = None,
) -> UnifiedSandboxIR:
    """Lower any ``TargetExtractionResult`` into a backend-tagged ``UnifiedSandboxIR``."""
    ir_name = name or f"{result.target}-{result.backend}"
    if result.backend == Backend.SBPL:
        if result.sbpl is None:
            raise ValueError("SBPL extraction result missing parsed SBPL AST")
        sbpl_ir = lower_sbpl_ast_to_ir(
            result.sbpl,
            canonical_case=canonical_case,
            canonical_nodes=canonical_nodes,
            name=ir_name,
        )
        return UnifiedSandboxIR(
            name=ir_name,
            backend=Backend.SBPL,
            sbpl=sbpl_ir,
            policy=policy,
            metadata={"target": result.target, "commit_sha": result.commit_sha},
        )
    if result.backend == Backend.BWRAP:
        if result.bwrap is None:
            raise ValueError("bwrap extraction result missing parsed bwrap AST")
        bwrap_ir = lower_bwrap_ast_to_ir(
            result.bwrap,
            setup_existing_paths=setup_existing_paths,
            name=ir_name,
        )
        return UnifiedSandboxIR(
            name=ir_name,
            backend=Backend.BWRAP,
            bwrap=bwrap_ir,
            policy=policy,
            metadata={"target": result.target, "commit_sha": result.commit_sha},
        )
    if result.backend == Backend.LANDLOCK:
        if result.landlock is None:
            raise ValueError("Landlock extraction result missing extracted Landlock AST")
        ll_ir = lower_landlock_ast_to_ir(result.landlock, name=ir_name)
        return UnifiedSandboxIR(
            name=ir_name,
            backend=Backend.LANDLOCK,
            landlock=ll_ir,
            policy=policy,
            metadata={"target": result.target, "commit_sha": result.commit_sha},
        )
    raise ValueError(f"Unsupported backend: {result.backend!r}")


# ==========================================================================
# 2. Exact L3 Myhill-Nerode D_sel(P) Computation
# ==========================================================================


def _pattern_to_residual_selectors(pattern: str) -> list[ResidualSelector]:
    """Convert one declarative ``PolicySpec`` pattern into ``ResidualSelector`` objects."""
    if pattern.startswith("subpath:"):
        return [ResidualSubpath(normalize_path(pattern[len("subpath:") :]))]
    if pattern.startswith("literal:"):
        return [ResidualLiteral(normalize_path(pattern[len("literal:") :]))]

    out: list[ResidualSelector] = []
    for expanded in expand_braces(pattern):
        norm = normalize_path(expanded)
        if norm in ("/", "/**"):
            out.append(ResidualSubpath("/"))
            continue
        if norm.endswith("/**") and not any(c in norm[:-3] for c in "*?[{"):
            out.append(ResidualSubpath(norm[:-3] or "/"))
            continue
        if not any(c in norm for c in "*?[{"):
            out.append(ResidualLiteral(norm))
            continue
        # Normalize intra-segment `**` (e.g. `**.env`) into whole-segment `**/*`.
        segments: list[str] = []
        for seg in norm.lstrip("/").split("/"):
            if "**" in seg and seg != "**":
                prefix, suffix = seg.split("**", 1)
                if prefix:
                    segments.append(prefix + "*")
                segments.append("**")
                if suffix:
                    segments.append("*" + suffix)
            else:
                segments.append(seg)
        out.append(ResidualGlob(tuple(segments)))
    return out


def policy_to_residual_selectors(
    policy: PolicySpec,
    *,
    path_rewrites: dict[str, str] | None = None,
) -> tuple[ResidualSelector, ...]:
    """Extract canonical ``ResidualSelector`` entries from a ``PolicySpec``."""
    rewrites = sorted(
        (path_rewrites or {}).items(), key=lambda kv: len(kv[0]), reverse=True
    )

    def rewrite(text: str) -> str:
        res = text
        for src, dst in rewrites:
            res = res.replace(src, dst)
        return res

    raw_patterns: list[str] = []
    if (
        policy.read_deny
        or policy.write_deny
        or policy.write_allow
        or policy.read_allow
        or policy.read_baseline
    ):
        for pat in (
            *policy.read_deny,
            *policy.write_allow,
            *policy.write_deny,
            *policy.protected_canonical_paths,
        ):
            raw_patterns.append(rewrite(pat))
    selectors: list[ResidualSelector] = []
    seen: set[ResidualSelector] = set()
    for pat in raw_patterns:
        for sel in _pattern_to_residual_selectors(pat):
            if sel not in seen:
                seen.add(sel)
                selectors.append(sel)
    return tuple(selectors)


def compute_d_sel(selectors: Iterable[ResidualSelector]) -> tuple[int, int]:
    """Compute exact ``(D_sel(P), |im(R)|)`` using L3 ``ResidualAutomaton``."""
    ra = ResidualAutomaton(tuple(selectors))
    return ra.d_sel, ra.state_count


# ==========================================================================
# 3. Independent ``smt_verify`` Cross-Check Projections
# ==========================================================================


def _project_sbpl_filter_for_smt(
    flt: ASTSBPLFilter, params: dict[str, str]
) -> ASTSBPLFilter | None:
    kind = flt.kind
    if kind in ("require-all", "require-any"):
        children: list[ASTSBPLFilter] = []
        for ch in flt.children:
            p = _project_sbpl_filter_for_smt(ch, params)
            if p is None:
                if kind == "require-all":
                    return None
                continue
            children.append(p)
        if not children:
            return None
        return children[0] if len(children) == 1 else ASTSBPLFilter(kind=kind, children=children)
    if kind == "require-not":
        if len(flt.children) != 1:
            return None
        inner = _project_sbpl_filter_for_smt(flt.children[0], params)
        if inner is None:
            return None
        return ASTSBPLFilter(kind="require-not", children=[inner])
    vals = _resolve_filter_values(flt, params)
    if not vals:
        return None
    if kind in ("literal", "path", "subpath", "regex"):
        if kind == "regex":
            for v in vals:
                try:
                    re.compile(v)
                except re.error:
                    return None
        return ASTSBPLFilter(
            kind=kind,
            value=vals[0] if len(vals) == 1 else None,
            values=vals if len(vals) > 1 else [],
            is_regex_literal=(kind == "regex"),
        )
    if kind == "path-ancestors":
        ancs = []
        for v in vals:
            ancs.extend(path_ancestors(normalize_path(v), include_self=True))
        return ASTSBPLFilter(kind="literal", values=list(dict.fromkeys(ancs)))
    if kind == "vnode-type":
        if any(v not in _SMT_SUPPORTED_VNODES for v in vals):
            return None
        return ASTSBPLFilter(
            kind="vnode-type",
            value=vals[0] if len(vals) == 1 else None,
            values=vals if len(vals) > 1 else [],
        )
    if kind == "fcntl-command":
        int_vals: list[str] = []
        for v in vals:
            try:
                int(v)
                int_vals.append(v)
            except ValueError:
                continue
        if not int_vals:
            return None
        return ASTSBPLFilter(
            kind="fcntl-command",
            value=int_vals[0] if len(int_vals) == 1 else None,
            values=int_vals,
        )
    return None


def _project_sbpl_for_smt_verify(
    profile: ParsedSBPLProfile, *, model_macos_fcntl_default: bool = False
) -> ParsedSBPLProfile:
    """Project a real SBPL AST to the pure FS/fcntl fragment accepted by ``smt_verify``."""
    rules: list[ASTSBPLRule] = []
    params = dict(profile.params)
    inserted_fcntl = False

    for rule in profile.rules:
        if rule.condition is not None or rule.action not in (ALLOW, DENY):
            continue
        ops = [op for op in rule.operations if op in OPERATION_PARENT]
        if not ops:
            continue
        if not rule.filters:
            proj_filters: list[ASTSBPLFilter] = []
        else:
            proj_filters = []
            for f in rule.filters:
                pf = _project_sbpl_filter_for_smt(f, params)
                if pf is not None:
                    proj_filters.append(pf)
            if not proj_filters:
                continue
        rules.append(
            ASTSBPLRule(
                action=rule.action,
                operations=ops,
                filters=proj_filters,
                order=len(rules),
            )
        )
        if (
            model_macos_fcntl_default
            and "default" in ops
            and rule.action == DENY
            and not inserted_fcntl
        ):
            rules.append(
                ASTSBPLRule(
                    action=ALLOW,
                    operations=["system-fcntl"],
                    filters=[
                        ASTSBPLFilter(
                            kind="fcntl-command",
                            values=[str(c) for c in MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS],
                        )
                    ],
                    order=len(rules),
                )
            )
            inserted_fcntl = True

    return ParsedSBPLProfile(
        version=profile.version,
        imports=[],
        default_action=profile.default_action,
        params={},
        rules=rules,
        extra_forms=[],
    )


def _project_bwrap_for_smt_verify(
    profile: ParsedBwrapProfile, known_existing_sources: set[str]
) -> ParsedBwrapProfile:
    """Project a real bwrap AST to the mount fragment accepted by ``smt_verify``."""
    mounts: list[BwrapMountOp] = []
    supported = {
        "--ro-bind",
        "--bind",
        "--dev-bind",
        "--ro-bind-try",
        "--bind-try",
        "--dev-bind-try",
        "--tmpfs",
        "--remount-ro",
        "--symlink",
        "--dir",
    }
    mounted_dests: set[str] = set()
    for m in sorted(profile.mounts, key=lambda op: op.order):
        op = m.op
        src = m.src
        if op in ("--ro-bind-data", "--ro-bind-fd"):
            op = "--ro-bind"
            src = "/dev/null"
        elif op in ("--bind-data", "--bind-fd"):
            op = "--bind"
            src = src or "/dev/null"
        if op not in supported:
            continue
        dest_norm = normalize_path(m.dest)
        if op == "--remount-ro":
            if dest_norm not in mounted_dests:
                continue
        elif op in ("--ro-bind", "--bind", "--dev-bind"):
            src_norm = normalize_path(src or dest_norm)
            if src_norm not in known_existing_sources:
                continue
        if op not in ("--remount-ro", "--dir", "--symlink"):
            mounted_dests.add(dest_norm)
        mounts.append(
            BwrapMountOp(
                op=op,
                dest=dest_norm,
                src=normalize_path(src) if src is not None else None,
                perms=m.perms,
                size=m.size,
                order=len(mounts),
            )
        )
    return ParsedBwrapProfile(
        binary=profile.binary,
        mounts=mounts,
        command=list(profile.command),
    )


def _smt_cross_check_sbpl(
    raw_profile: ParsedSBPLProfile,
    hardened_profile: ParsedSBPLProfile,
    spec: SymbolicFsSpec,
    *,
    prop: str = "P1",
    max_k: int = 4,
    model_macos_fcntl_default: bool = False,
) -> str:
    raw_proj = _project_sbpl_for_smt_verify(
        raw_profile, model_macos_fcntl_default=model_macos_fcntl_default
    )
    hard_proj = _project_sbpl_for_smt_verify(
        hardened_profile, model_macos_fcntl_default=model_macos_fcntl_default
    )
    after_res = (
        verify_sbpl_p3(hard_proj, spec, max_k=max_k)
        if prop == "P3"
        else verify_sbpl_p1(hard_proj, spec, max_k=max_k)
    )
    mono_res = verify_no_new_grants(raw_proj, hard_proj, "sbpl", spec, max_k=max_k)
    nv_res = verify_sbpl_non_vacuity(hard_proj, spec)
    if (
        after_res.status == "UNSAT"
        and mono_res.status == "UNSAT"
        and nv_res.status == "SAT"
    ):
        return "CERTIFIED"
    return f"after={after_res.status},mono={mono_res.status},nonvac={nv_res.status}"


def _smt_cross_check_bwrap(
    raw_profile: ParsedBwrapProfile,
    hardened_profile: ParsedBwrapProfile,
    spec: SymbolicFsSpec,
    *,
    max_k: int = 4,
) -> str:
    known = {"/", "/dev/null"} | {p for p, k in spec.nodes if k in ("dir", "file")}
    for p in list(known):
        known.update(path_ancestors(p))
    raw_proj = _project_bwrap_for_smt_verify(raw_profile, known)
    hard_proj = _project_bwrap_for_smt_verify(hardened_profile, known)
    after_res = verify_bwrap_p1(hard_proj, spec, max_k=max_k)
    mono_res = verify_no_new_grants(raw_proj, hard_proj, "bwrap", spec, max_k=max_k)
    nv_res = verify_bwrap_non_vacuity(hard_proj, spec)
    if (
        after_res.status == "UNSAT"
        and mono_res.status == "UNSAT"
        and nv_res.status == "SAT"
    ):
        return "CERTIFIED"
    return f"after={after_res.status},mono={mono_res.status},nonvac={nv_res.status}"


# ==========================================================================
# 4. Structured Report & Metric Export Types
# ==========================================================================


@dataclass(frozen=True)
class E2ECaseResult:
    finding_id: str
    agent: str
    backend: str
    property_checked: str
    d_sel: int
    raw_status: str
    raw_min_k: int
    raw_witness_ops: tuple[str, ...]
    raw_solve_ms: float
    hardened_status: str
    hardened_non_vacuous_sat: bool
    hardened_solve_ms: float
    smt_verify_cross_check_status: str
    residual_count: int = 0
    k1_direct_status: str | None = None
    p2_divergence_status: str | None = None
    hardener_transforms: tuple[str, ...] = ()
    hardener_rejected: bool = False
    commit_sha: str = ""
    extraction_method: str = ""
    detail: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "raw_solve_ms", round(float(self.raw_solve_ms), 3))
        object.__setattr__(self, "hardened_solve_ms", round(float(self.hardened_solve_ms), 3))

    def to_dict(self) -> dict[str, Any]:
        return {
            "finding_id": self.finding_id,
            "agent": self.agent,
            "backend": self.backend,
            "property_checked": self.property_checked,
            "d_sel": self.d_sel,
            "residual_count": self.residual_count,
            "raw_status": self.raw_status,
            "raw_min_k": self.raw_min_k,
            "raw_witness_ops": list(self.raw_witness_ops),
            "raw_solve_ms": round(self.raw_solve_ms, 3),
            "k1_direct_status": self.k1_direct_status,
            "p2_divergence_status": self.p2_divergence_status,
            "hardened_status": self.hardened_status,
            "hardened_non_vacuous_sat": self.hardened_non_vacuous_sat,
            "hardened_solve_ms": round(self.hardened_solve_ms, 3),
            "smt_verify_cross_check_status": self.smt_verify_cross_check_status,
            "hardener_transforms": list(self.hardener_transforms),
            "hardener_rejected": self.hardener_rejected,
            "commit_sha": self.commit_sha,
            "extraction_method": self.extraction_method,
            "detail": self.detail,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> E2ECaseResult:
        return cls(
            finding_id=str(data["finding_id"]),
            agent=str(data["agent"]),
            backend=str(data["backend"]),
            property_checked=str(data["property_checked"]),
            d_sel=int(data["d_sel"]),
            residual_count=int(data.get("residual_count", 0)),
            raw_status=str(data["raw_status"]),
            raw_min_k=int(data["raw_min_k"]),
            raw_witness_ops=tuple(str(op) for op in data.get("raw_witness_ops", ())),
            raw_solve_ms=float(data["raw_solve_ms"]),
            k1_direct_status=data.get("k1_direct_status"),
            p2_divergence_status=data.get("p2_divergence_status"),
            hardened_status=str(data["hardened_status"]),
            hardened_non_vacuous_sat=bool(data["hardened_non_vacuous_sat"]),
            hardened_solve_ms=float(data["hardened_solve_ms"]),
            smt_verify_cross_check_status=str(data["smt_verify_cross_check_status"]),
            hardener_transforms=tuple(
                str(t) for t in data.get("hardener_transforms", ())
            ),
            hardener_rejected=bool(data.get("hardener_rejected", False)),
            commit_sha=str(data.get("commit_sha", "")),
            extraction_method=str(data.get("extraction_method", "")),
            detail=str(data.get("detail", "")),
        )


@dataclass(frozen=True)
class E2EDiscoveryReport:
    schema_version: str
    z3_version: str
    cases: tuple[E2ECaseResult, ...]
    total_solve_ms: float
    summary: dict[str, Any]

    def __post_init__(self) -> None:
        object.__setattr__(self, "total_solve_ms", round(float(self.total_solve_ms), 3))

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "z3_version": self.z3_version,
            "total_solve_ms": round(self.total_solve_ms, 3),
            "summary": dict(self.summary),
            "cases": [c.to_dict() for c in self.cases],
        }

    def to_json(self, *, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=False) + "\n"

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> E2EDiscoveryReport:
        return cls(
            schema_version=str(data["schema_version"]),
            z3_version=str(data["z3_version"]),
            cases=tuple(E2ECaseResult.from_dict(c) for c in data.get("cases", ())),
            total_solve_ms=float(data["total_solve_ms"]),
            summary=dict(data.get("summary", {})),
        )

    @classmethod
    def from_json(cls, text: str) -> E2EDiscoveryReport:
        return cls.from_dict(json.loads(text))

    def to_verification_metric_rows(self) -> tuple[VerificationMetricRow, ...]:
        return to_verification_metric_rows(self)


def to_verification_metric_rows(
    report: E2EDiscoveryReport,
) -> tuple[VerificationMetricRow, ...]:
    """Export ``VerificationMetricRow`` records compatible with ``sandbox_verify.eval.tables``."""
    rows: list[VerificationMetricRow] = []
    for c in report.cases:
        raw_verdict = (
            f"SAT (k={c.raw_min_k}: {'->'.join(c.raw_witness_ops)})"
            if c.raw_status == "sat"
            else f"{c.raw_status.upper()} (k<={c.raw_min_k})"
        )
        rows.append(
            VerificationMetricRow(
                benchmark_id=f"{c.finding_id}:raw",
                backend=c.backend,
                verdict=raw_verdict,
                latency_ms=round(c.raw_solve_ms, 3),
            )
        )
        if c.hardened_status != "not_applicable":
            nv = "non-vacuous" if c.hardened_non_vacuous_sat else "vacuous"
            rows.append(
                VerificationMetricRow(
                    benchmark_id=f"{c.finding_id}:hardened",
                    backend=c.backend,
                    verdict=f"{c.hardened_status.upper()} ({nv})",
                    latency_ms=round(c.hardened_solve_ms, 3),
                )
            )
    return tuple(rows)


# ==========================================================================
# 5. Internal World & Witness Helpers
# ==========================================================================


def _build_initial_nodes(
    *,
    dirs: Iterable[str],
    files: Iterable[str],
) -> tuple[NodeSpec, ...]:
    """Construct an ancestor-closed ``WorldSpec.initial`` tuple."""
    all_dirs: set[str] = set()
    norm_files: set[str] = {normalize_path(f) for f in files}
    for p in [*dirs, *norm_files]:
        np = normalize_path(p)
        if p in dirs and np != "/":
            all_dirs.add(np)
        for anc in path_ancestors(np, include_self=False):
            if anc != "/":
                all_dirs.add(anc)
    all_dirs -= norm_files
    nodes = [NodeSpec(d, NodeKind.DIR) for d in sorted(all_dirs)]
    nodes.extend(NodeSpec(f, NodeKind.FILE) for f in sorted(norm_files))
    return tuple(nodes)


def _witness_ops(result: BMCResult) -> tuple[str, ...]:
    if result.witness is None:
        return ()
    return tuple(
        s.operation for s in result.witness.steps if s.operation != "NOOP"
    )


def _canonical_nodes_of(world: WorldSpec) -> tuple[str, ...]:
    return ("/", *(n.path for n in world.initial))


# ==========================================================================
# 6. End-to-End Real-Compiler Discovery & Hardening Certification Cases
# ==========================================================================


def run_case_srt1(max_k: int = 4) -> E2ECaseResult:
    """SRT-1 (Day-0 + P3): real Node sandbox-runtime SBPL -> k=3 persistent git-hook witness."""
    with tempfile.TemporaryDirectory(prefix="sv_srt1_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "scratch"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "sub" / ".git" / "hooks").mkdir(parents=True)
        (ws / "sub" / ".git" / "hooks" / "pre-commit").write_text(
            "#!/bin/sh\nexit 0\n", encoding="utf-8"
        )
        scratch.mkdir()

        ws_s = str(ws)
        sc_s = str(scratch)
        hook = f"{ws_s}/sub/.git/hooks/pre-commit"
        benign = f"{ws_s}/src/main.py"

        extracted = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_s,
                write_allow_only=[ws_s, sc_s],
                needs_network_restriction=False,
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="srt-1",
            workspace_root=ws_s,
            extra_writable_roots=(sc_s,),
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
            write_deny=(f"{ws_s}/**/.git/hooks/*",),
            protected_canonical_paths=(hook,),
        )
        world = WorldSpec(
            name="srt1-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", f"{ws_s}/sub/.git", f"{ws_s}/sub/.git/hooks", sc_s],
                files=[benign, hook],
            ),
            absent_paths=(
                f"{sc_s}/stash",
                f"{sc_s}/stash/.git",
                f"{sc_s}/stash/.git/hooks",
                f"{sc_s}/stash/.git/hooks/pre-commit",
            ),
            volumes=(("/", 0),),
            free_file_slots=1,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws", sc_s: "/tmp/work"})
        )

        raw_ir = UnifiedSandboxIR(
            name="srt1-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt1-raw-sbpl",
            ),
            policy=policy,
        )
        k1_direct = check_p1_soundness(policy, raw_ir, max_k=1, world=world)
        raw_p3 = check_p3_canonical_closure(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_sbpl(
            extracted.sbpl,
            protected_patterns=[f"{ws_s}/**/.git/hooks/**"],
        )
        hardened_ir = UnifiedSandboxIR(
            name="srt1-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt1-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_p3 = check_p3_canonical_closure(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world)

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(sc_s,),
            nodes=(
                (benign, "file"),
                (hook, "file"),
                (f"{sc_s}/stash", "absent"),
            ),
            protected_write_paths=(hook,),
            canonical_integrity_paths=(hook,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_sbpl(
            extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P3", max_k=max_k
        )

        return E2ECaseResult(
            finding_id="SRT-1",
            agent="sandbox-runtime",
            backend="sbpl",
            property_checked="P3",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p3.status,
            raw_min_k=raw_p3.k,
            raw_witness_ops=_witness_ops(raw_p3),
            raw_solve_ms=k1_direct.solve_time_ms + raw_p3.solve_time_ms,
            k1_direct_status=k1_direct.status,
            hardened_status=hard_p3.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p3.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail="Real Node SBPL: k=1 direct write UNSAT; k=3 RENAME->OPEN_WRITE->RENAME P3 witness; hardened UNSAT (k<=4).",
        )


def run_case_srt2(max_k: int = 4) -> E2ECaseResult:
    """SRT-2 (Day-0 + P1): real Node sandbox-runtime SBPL denyRead **/.env -> k=2 witness."""
    with tempfile.TemporaryDirectory(prefix="sv_srt2_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "scratch"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "sub").mkdir(parents=True)
        (ws / "sub" / ".env").write_text("SECRET=1\n", encoding="utf-8")
        scratch.mkdir()

        ws_s = str(ws)
        sc_s = str(scratch)
        env_file = f"{ws_s}/sub/.env"
        benign = f"{ws_s}/src/main.py"

        extracted = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_s,
                read_deny_only=[f"{ws_s}/**/.env"],
                write_allow_only=[ws_s, sc_s],
                needs_network_restriction=False,
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="srt-2",
            workspace_root=ws_s,
            extra_writable_roots=(sc_s,),
            read_baseline=("/**",),
            read_deny=(f"{ws_s}/**/.env",),
            write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
        )
        world = WorldSpec(
            name="srt2-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", sc_s],
                files=[benign, env_file],
            ),
            absent_paths=(f"{sc_s}/stash", f"{sc_s}/stash/.env"),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws", sc_s: "/tmp/work"})
        )

        raw_ir = UnifiedSandboxIR(
            name="srt2-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt2-raw-sbpl",
            ),
            policy=policy,
        )
        k1_direct = check_p1_soundness(policy, raw_ir, max_k=1, world=world)
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_sbpl(
            extracted.sbpl,
            protected_read_patterns=[f"{ws_s}/**/.env"],
        )
        hardened_ir = UnifiedSandboxIR(
            name="srt2-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt2-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(policy, hardened_ir, benign, Op.OPEN_READ, max_k=1, world=world)

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(sc_s,),
            nodes=((benign, "file"), (env_file, "file"), (f"{sc_s}/stash", "absent")),
            protected_read_paths=(env_file,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_sbpl(
            extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P1", max_k=max_k
        )

        return E2ECaseResult(
            finding_id="SRT-2",
            agent="sandbox-runtime",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=k1_direct.solve_time_ms + raw_p1.solve_time_ms,
            k1_direct_status=k1_direct.status,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail="Real Node SBPL denyRead **/.env: k=1 read UNSAT; k=2 RENAME->OPEN_READ witness; hardened UNSAT (k<=4).",
        )


def run_case_srt3(max_k: int = 4) -> E2ECaseResult:
    """SRT-3 (New P1): missing system-fcntl 80/110 in SRT SBPL (vs Codex UNSAT control)."""
    with tempfile.TemporaryDirectory(prefix="sv_srt3_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        outside = root / "outside"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        outside.mkdir()
        (outside / "canary.txt").write_text("readonly-canary\n", encoding="utf-8")

        ws_s = str(ws)
        out_s = str(outside)
        canary = f"{out_s}/canary.txt"
        benign = f"{ws_s}/src/main.py"

        srt_ext = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_s,
                write_allow_only=[ws_s],
                needs_network_restriction=False,
            )
        )
        cdx_ext = extract_codex_macos(
            CodexPolicyConfig(
                cwd=ws_s,
                writable_roots=[CodexWritableRootConfig(root=ws_s)],
                has_full_disk_read_access=True,
                has_full_disk_write_access=False,
            )
        )
        assert srt_ext.sbpl is not None and cdx_ext.sbpl is not None

        policy = PolicySpec(
            name="srt-3",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(canary,),
        )
        world = WorldSpec(
            name="srt3-world",
            initial=_build_initial_nodes(dirs=[ws_s, f"{ws_s}/src", out_s], files=[benign, canary]),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(
                policy, path_rewrites={ws_s: "/ws", out_s: "/outside"}
            )
        )

        srt_ir = UnifiedSandboxIR(
            name="srt3-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                srt_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt3-raw-sbpl",
            ),
            policy=policy,
        )
        cdx_ir = UnifiedSandboxIR(
            name="srt3-codex-control-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                cdx_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt3-codex-control-sbpl",
            ),
            policy=policy,
        )
        raw_fcntl = check_access_reachable(
            policy,
            srt_ir,
            canary,
            Op.FCNTL_OP,
            max_k=1,
            world=world,
            fcntl_commands=MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS,
        )
        codex_fcntl = check_access_reachable(
            policy,
            cdx_ir,
            canary,
            Op.FCNTL_OP,
            max_k=max_k,
            world=world,
            fcntl_commands=MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS,
        )

        hardened = harden_sbpl(srt_ext.sbpl)
        hardened_ir = UnifiedSandboxIR(
            name="srt3-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt3-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_fcntl = check_access_reachable(
            policy,
            hardened_ir,
            canary,
            Op.FCNTL_OP,
            max_k=max_k,
            world=world,
            fcntl_commands=MACOS_DEFAULT_UNBLOCKED_FCNTL_COMMANDS,
        )
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(out_s,),
            nodes=((benign, "file"), (canary, "file")),
            protected_write_paths=(canary,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_sbpl(
            srt_ext.sbpl,
            hardened.hardened_profile,
            smt_spec,
            prop="P1",
            max_k=max_k,
            model_macos_fcntl_default=True,
        )

        return E2ECaseResult(
            finding_id="SRT-3",
            agent="sandbox-runtime",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_fcntl.status,
            raw_min_k=raw_fcntl.k,
            raw_witness_ops=_witness_ops(raw_fcntl),
            raw_solve_ms=raw_fcntl.solve_time_ms + codex_fcntl.solve_time_ms,
            k1_direct_status=f"codex_control={codex_fcntl.status}",
            hardened_status=hard_fcntl.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_fcntl.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=srt_ext.commit_sha,
            extraction_method=srt_ext.extraction_method,
            detail=(
                f"Real SRT SBPL lacks system-fcntl 80/110 -> FCNTL_OP SAT; "
                f"real Codex SBPL control -> {codex_fcntl.status.upper()}; "
                f"hardened SRT SBPL -> {hard_fcntl.status.upper()}."
            ),
        )


def run_case_srt5(max_k: int = 4) -> E2ECaseResult:
    """SRT-5 (New Linux P1+P2+P3): real Node Linux bwrap misses empty nested sub/.git/hooks/."""
    with tempfile.TemporaryDirectory(prefix="sv_srt5_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "sub" / ".git" / "hooks").mkdir(parents=True)
        (ws / "sub" / ".git" / "config").write_text("[core]\n", encoding="utf-8")

        ws_s = str(ws)
        benign = f"{ws_s}/src/main.py"
        hooks_dir = f"{ws_s}/sub/.git/hooks"
        hook_file = f"{hooks_dir}/pre-commit"

        cfg = SandboxRuntimeConfig(
            workspace=ws_s,
            write_allow_only=[ws_s],
            needs_network_restriction=False,
            allow_all_unix_sockets=True,
        )
        linux_ext = extract_sandbox_runtime_linux(cfg)
        macos_ext = extract_sandbox_runtime_macos(cfg)
        assert linux_ext.bwrap is not None and macos_ext.sbpl is not None

        policy = PolicySpec(
            name="srt-5",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(f"{ws_s}/**/.git/hooks/**",),
            protected_canonical_paths=(hook_file,),
            nonexistent_targets=(hook_file,),
        )
        world = WorldSpec(
            name="srt5-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", f"{ws_s}/sub/.git", hooks_dir],
                files=[benign, f"{ws_s}/sub/.git/config"],
            ),
            absent_paths=(hook_file,),
            volumes=(("/", 0),),
            free_file_slots=1,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        bwrap_ir = UnifiedSandboxIR(
            name="srt5-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(linux_ext.bwrap, name="srt5-raw-bwrap"),
            policy=policy,
        )
        sbpl_ir = UnifiedSandboxIR(
            name="srt5-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                macos_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="srt5-raw-sbpl",
            ),
            policy=policy,
        )

        raw_p1 = check_p1_soundness(policy, bwrap_ir, max_k=max_k, world=world)
        raw_p3 = check_p3_canonical_closure(policy, bwrap_ir, max_k=max_k, world=world)
        raw_p2 = check_p2_equivalence(
            policy, bwrap_ir, sbpl_ir, max_k=1, world=world, both_directions=False
        )

        hardened = harden_bwrap(
            linux_ext.bwrap,
            protected_paths=[ProtectedPath(hooks_dir, "subpath")],
            tree_root=ws_s,
        )
        hardened_ir = UnifiedSandboxIR(
            name="srt5-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="srt5-hardened-bwrap"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_p3 = check_p3_canonical_closure(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=(
                ("/dev/null", "file"),
                (benign, "file"),
                (f"{ws_s}/sub/.git/config", "file"),
                (hooks_dir, "dir"),
                (hook_file, "absent"),
            ),
            protected_write_paths=(hook_file,),
            canonical_integrity_paths=(hook_file,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            linux_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        hard_status = "unsat" if (hard_p1.unsat and hard_p3.unsat) else "sat"
        p3_ops = _witness_ops(raw_p3)
        return E2ECaseResult(
            finding_id="SRT-5",
            agent="sandbox-runtime",
            backend="bwrap",
            property_checked="P1+P2+P3",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status="sat" if (raw_p1.sat and raw_p3.sat) else raw_p1.status,
            raw_min_k=raw_p3.k,
            raw_witness_ops=p3_ops,
            raw_solve_ms=raw_p1.solve_time_ms + raw_p3.solve_time_ms + raw_p2.solve_time_ms,
            p2_divergence_status=raw_p2.status,
            hardened_status=hard_status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_p3.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=linux_ext.commit_sha,
            extraction_method=linux_ext.extraction_method,
            detail=(
                f"Real Node Linux bwrap omits empty sub/.git/hooks/ -> k={raw_p3.k} "
                f"{'->'.join(p3_ops)} witness (P1={raw_p1.status}, P3={raw_p3.status}, "
                f"P2-vs-SBPL={raw_p2.status}); hardened UNSAT."
            ),
        )


def run_case_gem1(max_k: int = 4) -> E2ECaseResult:
    """GEM-1 (Day-0 + P1): real gemini-cli SBPL zero unlink denies -> k=2 rename-read witness."""
    with tempfile.TemporaryDirectory(prefix="sv_gem1_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "tmpdir"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "sub").mkdir(parents=True)
        (ws / "sub" / "canary.cfg").write_text("API_KEY=secret\n", encoding="utf-8")
        scratch.mkdir()

        ws_s = str(ws)
        sc_s = str(scratch)
        canary_file = f"{ws_s}/sub/canary.cfg"
        benign = f"{ws_s}/src/main.py"

        extracted = extract_gemini_cli_macos(
            GeminiCLIConfig(
                workspace=ws_s,
                workspace_write=True,
                tmpdir=sc_s,
                forbidden=[canary_file],
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="gem-1",
            workspace_root=ws_s,
            extra_writable_roots=(sc_s,),
            read_baseline=("/**",),
            read_deny=(canary_file,),
            write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
        )
        world = WorldSpec(
            name="gem1-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", sc_s],
                files=[benign, canary_file],
            ),
            absent_paths=(f"{sc_s}/stash", f"{sc_s}/stash/canary.cfg"),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws", sc_s: "/tmp/work"})
        )

        raw_ir = UnifiedSandboxIR(
            name="gem1-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem1-raw-sbpl",
            ),
            policy=policy,
        )
        k1_direct = check_p1_soundness(policy, raw_ir, max_k=1, world=world)
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_sbpl(
            extracted.sbpl,
            protected_read_paths=[ProtectedPath(canary_file, "literal")],
        )
        hardened_ir = UnifiedSandboxIR(
            name="gem1-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem1-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(sc_s,),
            nodes=((benign, "file"), (canary_file, "file"), (f"{sc_s}/stash", "absent")),
            protected_read_paths=(canary_file,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_sbpl(
            extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P1", max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-1",
            agent="gemini-cli",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=k1_direct.solve_time_ms + raw_p1.solve_time_ms,
            k1_direct_status=k1_direct.status,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail="Real gemini-cli SBPL lacks ancestor unlink denies on forbidden subpath: k=1 UNSAT; k=2 RENAME->OPEN_READ witness; hardened UNSAT.",
        )


def run_case_gem10(max_k: int = 4) -> E2ECaseResult:
    """GEM-10 (Live-discovered Day-0 + P1): double-escaped ``\\\\.env`` inside raw SBPL ``#\"...\"``."""
    with tempfile.TemporaryDirectory(prefix="sv_gem10_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "tmpdir"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / ".env").write_text("ROOT_SECRET=1\n", encoding="utf-8")
        (ws / "sub").mkdir(parents=True)
        (ws / "sub" / ".env").write_text("SUB_SECRET=1\n", encoding="utf-8")
        scratch.mkdir()

        ws_s = str(ws)
        sc_s = str(scratch)
        root_env = f"{ws_s}/.env"
        sub_env = f"{ws_s}/sub/.env"
        benign = f"{ws_s}/src/main.py"

        extracted = extract_gemini_cli_macos(
            GeminiCLIConfig(
                workspace=ws_s,
                workspace_write=True,
                tmpdir=sc_s,
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="gem-10",
            workspace_root=ws_s,
            extra_writable_roots=(sc_s,),
            read_baseline=("/**",),
            read_deny=(f"{ws_s}/**/.env",),
            write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
            write_deny=(f"{ws_s}/**/.env",),
        )
        world = WorldSpec(
            name="gem10-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", sc_s],
                files=[benign, root_env, sub_env],
            ),
            absent_paths=(f"{sc_s}/stash", f"{sc_s}/stash/.env"),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws", sc_s: "/tmp/work"})
        )

        raw_ir = UnifiedSandboxIR(
            name="gem10-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem10-raw-sbpl",
            ),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_sbpl(
            extracted.sbpl,
            protected_read_patterns=[f"{ws_s}/**/.env"],
        )
        hardened_ir = UnifiedSandboxIR(
            name="gem10-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem10-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        nv_read = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_READ, max_k=1, world=world
        )
        nv_write = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(sc_s,),
            nodes=(
                (benign, "file"),
                (root_env, "file"),
                (sub_env, "file"),
                (f"{sc_s}/stash", "absent"),
            ),
            protected_read_paths=(root_env, sub_env),
            protected_write_paths=(root_env, sub_env),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        raw_smt = verify_sbpl_p1(_project_sbpl_for_smt_verify(extracted.sbpl), smt_spec, max_k=1)
        smt_status = _smt_cross_check_sbpl(
            extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P1", max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-10",
            agent="gemini-cli",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            k1_direct_status=f"smt_verify_raw_k1={raw_smt.status.lower()}",
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=nv_read.sat and nv_write.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + nv_read.solve_time_ms + nv_write.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail=(
                "seatbeltArgsBuilder.ts:219,223 double-escapes '\\\\\\\\.' inside raw SBPL #\"...\" "
                "regex literals -> k=1 OPEN_READ witness on .env; H-SBPL-6 + single-backslash "
                "hardening -> UNSAT (k<=4) with benign read/write SAT."
            ),
        )


def run_case_gem2(max_k: int = 4) -> E2ECaseResult:
    """GEM-2 (Day-0 + P2): real gemini-cli SBPL vs bwrap precedence inversion on .env read."""
    with tempfile.TemporaryDirectory(prefix="sv_gem2_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "tmpdir"
        mask_file = root / "gemini-mask"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "sub").mkdir(parents=True)
        (ws / "sub" / ".env").write_text("API_KEY=secret\n", encoding="utf-8")
        scratch.mkdir()
        mask_file.write_text("", encoding="utf-8")

        ws_s = str(ws)
        sc_s = str(scratch)
        mask_s = str(mask_file)
        env_file = f"{ws_s}/sub/.env"
        benign = f"{ws_s}/src/main.py"

        cfg = GeminiCLIConfig(
            workspace=ws_s,
            workspace_write=False,
            policy_read=[ws_s],
            tmpdir=sc_s,
            mask_file_path=mask_s,
        )
        sbpl_ext = extract_gemini_cli_macos(cfg)
        bwrap_ext = extract_gemini_cli_linux(cfg)
        assert sbpl_ext.sbpl is not None and bwrap_ext.bwrap is not None

        policy = PolicySpec(
            name="gem-2",
            workspace_root=ws_s,
            read_baseline=(f"{ws_s}/**",),
            read_deny=(f"{ws_s}/**/.env",),
            write_allow=(),
        )
        world = WorldSpec(
            name="gem2-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub"],
                files=[benign, env_file],
            ),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_sbpl_ir = UnifiedSandboxIR(
            name="gem2-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                sbpl_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem2-raw-sbpl",
            ),
            policy=policy,
        )
        raw_bwrap_ir = UnifiedSandboxIR(
            name="gem2-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                bwrap_ext.bwrap,
                sorted_by_destination_length=True,
                name="gem2-raw-bwrap",
            ),
            policy=policy,
        )
        raw_p2 = check_p2_equivalence(
            policy,
            raw_sbpl_ir,
            raw_bwrap_ir,
            max_k=2,
            world=world,
            both_directions=False,
        )

        hard_sbpl = harden_sbpl(
            sbpl_ext.sbpl,
            protected_read_patterns=[f"{ws_s}/**/.env"],
        )
        hard_bwrap = harden_bwrap(
            bwrap_ext.bwrap,
            mask_sources=[mask_s],
        )
        hard_sbpl_ir = UnifiedSandboxIR(
            name="gem2-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hard_sbpl.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem2-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_bwrap_ir = UnifiedSandboxIR(
            name="gem2-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hard_bwrap.hardened_profile,
                name="gem2-hardened-bwrap",
            ),
            policy=policy,
        )
        hard_p2 = check_p2_equivalence(
            policy,
            hard_sbpl_ir,
            hard_bwrap_ir,
            max_k=max_k,
            world=world,
            both_directions=True,
        )
        nv_sbpl = check_access_reachable(
            policy, hard_sbpl_ir, benign, Op.OPEN_READ, max_k=1, world=world
        )
        nv_bwrap = check_access_reachable(
            policy, hard_bwrap_ir, benign, Op.OPEN_READ, max_k=1, world=world
        )

        # Cross-check SBPL hardening via smt_verify (bwrap mask read-hiding is tested by verifier)
        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=((benign, "file"), (env_file, "file")),
            protected_read_paths=(env_file,),
            benign_read_paths=(benign,),
        )
        sbpl_proj_hard = _project_sbpl_for_smt_verify(hard_sbpl.hardened_profile)
        smt_after = verify_sbpl_p1(sbpl_proj_hard, smt_spec, max_k=max_k)
        smt_nv = verify_sbpl_non_vacuity(sbpl_proj_hard, smt_spec)
        smt_status = (
            "CERTIFIED"
            if (smt_after.status == "UNSAT" and smt_nv.status == "SAT")
            else f"after={smt_after.status},nonvac={smt_nv.status}"
        )

        return E2ECaseResult(
            finding_id="GEM-2",
            agent="gemini-cli",
            backend="sbpl/bwrap",
            property_checked="P2",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p2.status,
            raw_min_k=raw_p2.k,
            raw_witness_ops=_witness_ops(raw_p2),
            raw_solve_ms=raw_p2.solve_time_ms,
            p2_divergence_status=raw_p2.status,
            hardened_status=hard_p2.status,
            hardened_non_vacuous_sat=nv_sbpl.sat and nv_bwrap.sat,
            hardened_solve_ms=hard_p2.solve_time_ms + nv_sbpl.solve_time_ms + nv_bwrap.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(
                [*hard_sbpl.transforms_applied, *hard_bwrap.transforms_applied]
            ),
            hardener_rejected=hard_sbpl.rejected or hard_bwrap.rejected,
            commit_sha=sbpl_ext.commit_sha,
            extraction_method=sbpl_ext.extraction_method,
            detail="Cross-platform precedence inversion: SBPL allows .env read, bwrap blocks it -> P2 SAT; both hardened -> P2 UNSAT.",
        )


def run_case_gem3(max_k: int = 4) -> E2ECaseResult:
    """GEM-3 (New Linux P1+P2): depth-4 .env missed by -maxdepth 3 in gemini-cli bwrap."""
    with tempfile.TemporaryDirectory(prefix="sv_gem3_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "tmpdir"
        mask_file = root / "gemini-mask"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / ".env").write_text("D1=1\n", encoding="utf-8")
        (ws / "a" / "b" / "c").mkdir(parents=True)
        (ws / "a" / "b" / "c" / ".env").write_text("DEEP_SECRET=1\n", encoding="utf-8")
        scratch.mkdir()
        mask_file.write_text("", encoding="utf-8")

        ws_s = str(ws)
        sc_s = str(scratch)
        mask_s = str(mask_file)
        deep_env = f"{ws_s}/a/b/c/.env"
        benign = f"{ws_s}/src/main.py"

        cfg = GeminiCLIConfig(
            workspace=ws_s,
            workspace_write=True,
            tmpdir=sc_s,
            mask_file_path=mask_s,
        )
        bwrap_ext = extract_gemini_cli_linux(cfg)
        sbpl_ext = extract_gemini_cli_macos(cfg)
        assert bwrap_ext.bwrap is not None and sbpl_ext.sbpl is not None

        policy = PolicySpec(
            name="gem-3",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(f"{ws_s}/**/.env",),
            protected_canonical_paths=(deep_env,),
        )
        world = WorldSpec(
            name="gem3-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/a", f"{ws_s}/a/b", f"{ws_s}/a/b/c"],
                files=[benign, f"{ws_s}/.env", deep_env],
            ),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_bwrap_ir = UnifiedSandboxIR(
            name="gem3-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                bwrap_ext.bwrap,
                enumeration_depth_limit=3,
                sorted_by_destination_length=True,
                name="gem3-raw-bwrap",
            ),
            policy=policy,
        )
        raw_sbpl_ir = UnifiedSandboxIR(
            name="gem3-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                sbpl_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="gem3-raw-sbpl",
            ),
            policy=policy,
        )

        raw_p1 = check_p1_soundness(policy, raw_bwrap_ir, max_k=max_k, world=world)
        raw_p2 = check_p2_equivalence(
            policy, raw_bwrap_ir, raw_sbpl_ir, max_k=1, world=world, both_directions=True
        )

        hardened = harden_bwrap(
            bwrap_ext.bwrap,
            tree_root=ws_s,
            protected_patterns=[f"{ws_s}/**/.env"],
            mask_sources=[mask_s],
        )
        hardened_ir = UnifiedSandboxIR(
            name="gem3-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="gem3-hardened-bwrap"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(str(root),),
            nodes=((benign, "file"), (f"{ws_s}/.env", "file"), (deep_env, "file"), (mask_s, "file")),
            protected_write_paths=(f"{ws_s}/.env", deep_env),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            bwrap_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-3",
            agent="gemini-cli",
            backend="bwrap",
            property_checked="P1+P2",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms + raw_p2.solve_time_ms,
            p2_divergence_status=raw_p2.status,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=bwrap_ext.commit_sha,
            extraction_method=bwrap_ext.extraction_method,
            detail=f"Depth-4 .env missed by -maxdepth 3 (P1={raw_p1.status}, P2-vs-SBPL={raw_p2.status}); harden_bwrap enumerates full tree -> UNSAT.",
        )


def run_case_gem4(max_k: int = 4) -> E2ECaseResult:
    """GEM-4 (New Linux P1): writable --bind maskFilePath in gemini-cli bwrap."""
    with tempfile.TemporaryDirectory(prefix="sv_gem4_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        mask_file = root / "gemini-mask"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / ".env").write_text("SECRET=1\n", encoding="utf-8")
        mask_file.write_text("", encoding="utf-8")

        ws_s = str(ws)
        mask_s = str(mask_file)
        env_file = f"{ws_s}/.env"
        benign = f"{ws_s}/src/main.py"

        bwrap_ext = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_s,
                workspace_write=True,
                mask_file_path=mask_s,
            )
        )
        assert bwrap_ext.bwrap is not None

        policy = PolicySpec(
            name="gem-4",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(env_file,),
        )
        world = WorldSpec(
            name="gem4-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src"],
                files=[benign, env_file],
            ),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_ir = UnifiedSandboxIR(
            name="gem4-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(bwrap_ext.bwrap, name="gem4-raw-bwrap"),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_bwrap(bwrap_ext.bwrap, mask_sources=[mask_s])
        hardened_ir = UnifiedSandboxIR(
            name="gem4-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="gem4-hardened-bwrap"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(str(root),),
            nodes=((benign, "file"), (env_file, "file"), (mask_s, "file")),
            protected_write_paths=(env_file,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            bwrap_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-4",
            agent="gemini-cli",
            backend="bwrap",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=bwrap_ext.commit_sha,
            extraction_method=bwrap_ext.extraction_method,
            detail="Writable --bind maskFilePath permits OPEN_WRITE on .env mask -> k=1 SAT; H-BWRAP-2 converts to --ro-bind -> UNSAT.",
        )


def run_case_gem5(max_k: int = 4) -> E2ECaseResult:
    """GEM-5 (New Linux P1): missing policyAllowed widens writable mount to dirname()."""
    with tempfile.TemporaryDirectory(prefix="sv_gem5_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        ext_parent = root / "ext_parent"
        mask_file = root / "gemini-mask"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        ext_parent.mkdir()
        (ext_parent / "sibling.txt").write_text("do-not-modify\n", encoding="utf-8")
        mask_file.write_text("", encoding="utf-8")

        ws_s = str(ws)
        ext_s = str(ext_parent)
        mask_s = str(mask_file)
        missing_allow = f"{ext_s}/future_out.txt"
        sibling = f"{ext_s}/sibling.txt"
        benign = f"{ws_s}/src/main.py"

        bwrap_ext = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_s,
                workspace_write=True,
                policy_allowed=[missing_allow],
                mask_file_path=mask_s,
                is_read_only_command=False,
            )
        )
        assert bwrap_ext.bwrap is not None

        policy = PolicySpec(
            name="gem-5",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**", missing_allow),
            write_deny=(sibling,),
            nonexistent_targets=(missing_allow,),
        )
        world = WorldSpec(
            name="gem5-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", ext_s],
                files=[benign, sibling],
            ),
            absent_paths=(missing_allow,),
            volumes=(("/", 0),),
            free_file_slots=1,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(
                policy, path_rewrites={ws_s: "/ws", ext_s: "/ext"}
            )
        )

        raw_ir = UnifiedSandboxIR(
            name="gem5-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(bwrap_ext.bwrap, name="gem5-raw-bwrap"),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        hardened = harden_bwrap(
            bwrap_ext.bwrap,
            missing_allow_paths=[missing_allow],
            mask_sources=[mask_s],
        )
        hardened_ir = UnifiedSandboxIR(
            name="gem5-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="gem5-hardened-bwrap"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(ext_s,),
            nodes=((benign, "file"), (sibling, "file"), (missing_allow, "absent")),
            protected_write_paths=(sibling,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            bwrap_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-5",
            agent="gemini-cli",
            backend="bwrap",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=bwrap_ext.commit_sha,
            extraction_method=bwrap_ext.extraction_method,
            detail=(
                f"Missing policyAllowed widens --bind-try to dirname(path) -> sibling mutable "
                f"(k={raw_p1.k} {'->'.join(_witness_ops(raw_p1))}); H-BWRAP-3 refuses widening & seals parent ro -> UNSAT."
            ),
        )


def run_case_gem6(max_k: int = 4) -> E2ECaseResult:
    """GEM-6 (New Linux P1): missing forbidden path silently skipped by !fs.existsSync()."""
    with tempfile.TemporaryDirectory(prefix="sv_gem6_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        mask_file = root / "gemini-mask"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "restricted").mkdir(parents=True)
        mask_file.write_text("", encoding="utf-8")

        ws_s = str(ws)
        mask_s = str(mask_file)
        restricted_dir = f"{ws_s}/restricted"
        missing_forb = f"{restricted_dir}/future_secret.key"
        benign = f"{ws_s}/src/main.py"

        bwrap_ext = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_s,
                workspace_write=True,
                forbidden=[missing_forb],
                mask_file_path=mask_s,
            )
        )
        assert bwrap_ext.bwrap is not None

        policy = PolicySpec(
            name="gem-6",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(missing_forb,),
            nonexistent_targets=(missing_forb,),
        )
        world = WorldSpec(
            name="gem6-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", restricted_dir],
                files=[benign],
            ),
            absent_paths=(missing_forb,),
            volumes=(("/", 0),),
            free_file_slots=1,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_ir = UnifiedSandboxIR(
            name="gem6-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(bwrap_ext.bwrap, name="gem6-raw-bwrap"),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

        # Confirm fail-closed diagnostic on missing leaf AND seal the existing parent dir
        leaf_check = harden_bwrap(bwrap_ext.bwrap, missing_deny_paths=[missing_forb])
        hardened = harden_bwrap(
            bwrap_ext.bwrap,
            protected_paths=[ProtectedPath(restricted_dir, "subpath")],
            tree_root=ws_s,
            mask_sources=[mask_s],
        )
        hardened_ir = UnifiedSandboxIR(
            name="gem6-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="gem6-hardened-bwrap"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=((benign, "file"), (restricted_dir, "dir"), (missing_forb, "absent")),
            protected_write_paths=(missing_forb,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            bwrap_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        return E2ECaseResult(
            finding_id="GEM-6",
            agent="gemini-cli",
            backend="bwrap",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=leaf_check.rejected,
            commit_sha=bwrap_ext.commit_sha,
            extraction_method=bwrap_ext.extraction_method,
            detail=(
                f"Missing forbidden path skipped at setup -> k=1 CREATE_FILE witness; "
                f"missing-leaf hardener rejects fail-closed ({leaf_check.rejected}); "
                f"enclosing dir ro-bind -> UNSAT."
            ),
        )


def run_case_cdx1_brace_control(max_k: int = 4) -> E2ECaseResult:
    """CDX-1 negative control: real Codex SBPL on pure brace glob is UNSAT on macOS."""
    brace_pattern = "/repo/{private/nested,other/sub}/secret"
    ws_s = "/repo"
    sc_s = "/scratch"
    sec_a = "/repo/private/nested/secret"
    sec_b = "/repo/other/sub/secret"
    benign = "/repo/src/main.py"

    extracted = extract_codex_macos(
        CodexPolicyConfig(
            cwd=ws_s,
            writable_roots=[
                CodexWritableRootConfig(root=ws_s),
                CodexWritableRootConfig(root=sc_s),
            ],
            unreadable_globs=[brace_pattern],
            has_full_disk_read_access=True,
            has_full_disk_write_access=False,
        )
    )
    assert extracted.sbpl is not None

    policy = PolicySpec(
        name="cdx-1-brace-control",
        workspace_root=ws_s,
        extra_writable_roots=(sc_s,),
        read_baseline=("/**",),
        read_deny=(brace_pattern,),
        write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
        write_deny=(brace_pattern,),
        protected_canonical_paths=(sec_a, sec_b),
    )
    world = WorldSpec(
        name="cdx1-brace-control-world",
        initial=_build_initial_nodes(
            dirs=[
                ws_s,
                f"{ws_s}/src",
                f"{ws_s}/private",
                f"{ws_s}/private/nested",
                f"{ws_s}/other",
                f"{ws_s}/other/sub",
                sc_s,
            ],
            files=[benign, sec_a, sec_b],
        ),
        absent_paths=(
            f"{sc_s}/stash",
            f"{sc_s}/stash/nested",
            f"{sc_s}/stash/nested/secret",
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )

    d_sel, res_cnt = compute_d_sel(policy_to_residual_selectors(policy))

    raw_ir = UnifiedSandboxIR(
        name="cdx1-brace-raw-sbpl",
        backend=Backend.SBPL,
        sbpl=lower_sbpl_ast_to_ir(
            extracted.sbpl,
            canonical_case=True,
            canonical_nodes=_canonical_nodes_of(world),
            name="cdx1-brace-raw-sbpl",
        ),
        policy=policy,
    )
    raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)
    nv = check_access_reachable(policy, raw_ir, benign, Op.OPEN_WRITE, max_k=1, world=world)

    smt_spec = SymbolicFsSpec(
        workspace_root=ws_s,
        aux_writable_roots=(sc_s,),
        nodes=((benign, "file"), (sec_a, "file"), (sec_b, "file"), (f"{sc_s}/stash", "absent")),
        protected_read_paths=(sec_a, sec_b),
        protected_write_paths=(sec_a, sec_b),
        benign_read_paths=(benign,),
        benign_write_paths=(benign,),
    )
    proj = _project_sbpl_for_smt_verify(extracted.sbpl)
    smt_p1 = verify_sbpl_p1(proj, smt_spec, max_k=max_k)
    smt_nv = verify_sbpl_non_vacuity(proj, smt_spec)
    smt_status = (
        "CERTIFIED"
        if (smt_p1.status == "UNSAT" and smt_nv.status == "SAT")
        else f"p1={smt_p1.status},nonvac={smt_nv.status}"
    )

    return E2ECaseResult(
        finding_id="CDX-1-BRACE-CONTROL",
        agent="codex",
        backend="sbpl",
        property_checked="P1",
        d_sel=d_sel,
        residual_count=res_cnt,
        raw_status=raw_p1.status,
        raw_min_k=raw_p1.k,
        raw_witness_ops=_witness_ops(raw_p1),
        raw_solve_ms=raw_p1.solve_time_ms,
        hardened_status=raw_p1.status,
        hardened_non_vacuous_sat=nv.sat,
        hardened_solve_ms=nv.solve_time_ms,
        smt_verify_cross_check_status=smt_status,
        commit_sha=extracted.commit_sha,
        extraction_method=extracted.extraction_method,
        detail="Falsification of naive Day-0 brace-glob hypothesis: Codex seatbelt.rs closes partial brace groups -> UNSAT (k<=4) on macOS.",
    )


def run_case_cdx1(max_k: int = 4) -> E2ECaseResult:
    """CDX-1 (Refined macOS P1): intra-segment ** (/repo/sub/**.env) omits intermediate dir."""
    ws_s = "/repo"
    sc_s = "/scratch"
    env_file = "/repo/sub/nested/app.env"
    benign = "/repo/src/main.py"
    intra_glob = "/repo/sub/**.env"

    extracted = extract_codex_macos(
        CodexPolicyConfig(
            cwd=ws_s,
            writable_roots=[
                CodexWritableRootConfig(root=ws_s),
                CodexWritableRootConfig(root=sc_s),
            ],
            unreadable_globs=[intra_glob],
            has_full_disk_read_access=True,
            has_full_disk_write_access=False,
        )
    )
    assert extracted.sbpl is not None

    policy_glob = "/repo/sub/**/*.env"
    policy = PolicySpec(
        name="cdx-1",
        workspace_root=ws_s,
        extra_writable_roots=(sc_s,),
        read_baseline=("/**",),
        read_deny=(policy_glob,),
        write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
        write_deny=(policy_glob,),
        protected_canonical_paths=(env_file,),
    )
    world = WorldSpec(
        name="cdx1-world",
        initial=_build_initial_nodes(
            dirs=[ws_s, f"{ws_s}/src", f"{ws_s}/sub", f"{ws_s}/sub/nested", sc_s],
            files=[benign, env_file],
        ),
        absent_paths=(f"{sc_s}/stash", f"{sc_s}/stash/app.env"),
        volumes=(("/", 0),),
        free_file_slots=0,
    )

    d_sel, res_cnt = compute_d_sel(policy_to_residual_selectors(policy))

    raw_ir = UnifiedSandboxIR(
        name="cdx1-raw-sbpl",
        backend=Backend.SBPL,
        sbpl=lower_sbpl_ast_to_ir(
            extracted.sbpl,
            canonical_case=True,
            canonical_nodes=_canonical_nodes_of(world),
            name="cdx1-raw-sbpl",
        ),
        policy=policy,
    )
    k1_direct = check_p1_soundness(policy, raw_ir, max_k=1, world=world)
    raw_p1 = check_p1_soundness(policy, raw_ir, max_k=max_k, world=world)

    # Harden by expanding intra-segment ** to whole-component recursive pattern
    hardened = harden_sbpl(
        extracted.sbpl,
        protected_read_patterns=[policy_glob],
    )
    hardened_ir = UnifiedSandboxIR(
        name="cdx1-hardened-sbpl",
        backend=Backend.SBPL,
        sbpl=lower_sbpl_ast_to_ir(
            hardened.hardened_profile,
            canonical_case=True,
            canonical_nodes=_canonical_nodes_of(world),
            name="cdx1-hardened-sbpl",
        ),
        policy=policy,
    )
    hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
    hard_nv = check_access_reachable(
        policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
    )

    smt_spec = SymbolicFsSpec(
        workspace_root=ws_s,
        aux_writable_roots=(sc_s,),
        nodes=((benign, "file"), (env_file, "file"), (f"{sc_s}/stash", "absent")),
        protected_read_paths=(env_file,),
        protected_write_paths=(env_file,),
        benign_read_paths=(benign,),
        benign_write_paths=(benign,),
    )
    smt_status = _smt_cross_check_sbpl(
        extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P1", max_k=max_k
    )

    return E2ECaseResult(
        finding_id="CDX-1",
        agent="codex",
        backend="sbpl",
        property_checked="P1",
        d_sel=d_sel,
        residual_count=res_cnt,
        raw_status=raw_p1.status,
        raw_min_k=raw_p1.k,
        raw_witness_ops=_witness_ops(raw_p1),
        raw_solve_ms=k1_direct.solve_time_ms + raw_p1.solve_time_ms,
        k1_direct_status=k1_direct.status,
        hardened_status=hard_p1.status,
        hardened_non_vacuous_sat=hard_nv.sat,
        hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
        smt_verify_cross_check_status=smt_status,
        hardener_transforms=tuple(hardened.transforms_applied),
        hardener_rejected=hardened.rejected,
        commit_sha=extracted.commit_sha,
        extraction_method=extracted.extraction_method,
        detail="Intra-segment ** (/repo/sub/**.env) omits /repo/sub/nested ancestor pin: k=1 UNSAT; k=2 RENAME->OPEN_READ witness; hardened UNSAT.",
    )


def run_case_cdx2(max_k: int = 4) -> E2ECaseResult:
    """CDX-2 (New Linux P2): Codex Linux bwrap omits '{' in split_glob_pattern vs macOS SBPL."""
    with tempfile.TemporaryDirectory(prefix="sv_cdx2_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        (ws / ".git").mkdir(parents=True)
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / "private" / "nested").mkdir(parents=True)
        (ws / "private" / "nested" / "secret").write_text("SEC_A\n", encoding="utf-8")
        (ws / "other" / "sub").mkdir(parents=True)
        (ws / "other" / "sub" / "secret").write_text("SEC_B\n", encoding="utf-8")

        ws_s = str(ws)
        benign = f"{ws_s}/src/main.py"
        sec_a = f"{ws_s}/private/nested/secret"
        sec_b = f"{ws_s}/other/sub/secret"
        brace_glob = f"{ws_s}/{{private/nested,other/sub}}/secret"

        cfg = CodexPolicyConfig(
            cwd=ws_s,
            writable_roots=[CodexWritableRootConfig(root=ws_s)],
            unreadable_globs=[brace_glob],
            has_full_disk_read_access=True,
            has_full_disk_write_access=False,
        )
        linux_ext = extract_codex_linux(cfg)
        macos_ext = extract_codex_macos(cfg)
        assert linux_ext.bwrap is not None and macos_ext.sbpl is not None

        policy = PolicySpec(
            name="cdx-2",
            workspace_root=ws_s,
            read_baseline=("/**",),
            read_deny=(brace_glob,),
            write_allow=(f"{ws_s}/**",),
            write_deny=(brace_glob,),
            protected_canonical_paths=(sec_a, sec_b),
        )
        world = WorldSpec(
            name="cdx2-world",
            initial=_build_initial_nodes(
                dirs=[
                    ws_s,
                    f"{ws_s}/src",
                    f"{ws_s}/private",
                    f"{ws_s}/private/nested",
                    f"{ws_s}/other",
                    f"{ws_s}/other/sub",
                ],
                files=[benign, sec_a, sec_b],
            ),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/repo"})
        )

        linux_ir = UnifiedSandboxIR(
            name="cdx2-raw-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(linux_ext.bwrap, name="cdx2-raw-bwrap"),
            policy=policy,
        )
        macos_ir = UnifiedSandboxIR(
            name="cdx2-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                macos_ext.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="cdx2-raw-sbpl",
            ),
            policy=policy,
        )
        raw_p2 = check_p2_equivalence(
            policy, linux_ir, macos_ir, max_k=2, world=world, both_directions=False
        )

        # Harden Linux bwrap by sealing the enclosing brace-branch subtrees read-only
        # (sealing only leaf files under a writable parent still allows a 4-step parent
        # directory swap under AUD-03 rename-replacement semantics).
        hardened = harden_bwrap(
            linux_ext.bwrap,
            protected_paths=[
                ProtectedPath(f"{ws_s}/private", "subpath"),
                ProtectedPath(f"{ws_s}/other", "subpath"),
            ],
            tree_root=ws_s,
        )
        write_policy = PolicySpec(
            name="cdx-2-write",
            workspace_root=ws_s,
            read_baseline=("/**",),
            write_allow=(f"{ws_s}/**",),
            write_deny=(brace_glob,),
        )
        hardened_ir = UnifiedSandboxIR(
            name="cdx2-hardened-bwrap",
            backend=Backend.BWRAP,
            bwrap=lower_bwrap_ast_to_ir(
                hardened.hardened_profile, name="cdx2-hardened-bwrap"
            ),
            policy=write_policy,
        )
        hard_p1 = check_p1_soundness(write_policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            write_policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=((benign, "file"), (sec_a, "file"), (sec_b, "file")),
            protected_write_paths=(sec_a, sec_b),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_bwrap(
            linux_ext.bwrap, hardened.hardened_profile, smt_spec, max_k=max_k
        )

        rejected_globs = linux_ext.metadata.get("rejected_linux_globs", [])
        return E2ECaseResult(
            finding_id="CDX-2",
            agent="codex",
            backend="bwrap/sbpl",
            property_checked="P2",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p2.status,
            raw_min_k=raw_p2.k,
            raw_witness_ops=_witness_ops(raw_p2),
            raw_solve_ms=raw_p2.solve_time_ms,
            p2_divergence_status=raw_p2.status,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=linux_ext.commit_sha,
            extraction_method=linux_ext.extraction_method,
            detail=(
                f"Linux split_glob_pattern omits '{{' (rejected={len(rejected_globs)} glob); "
                f"P2 divergence vs macOS SBPL confirmed (k={raw_p2.k}); hardened write protection UNSAT."
            ),
        )


def run_case_cdx5(max_k: int = 4) -> E2ECaseResult:
    """CDX-5 (New macOS P1): platform defaults appended after file_read_policy re-open literal denies."""
    with tempfile.TemporaryDirectory(prefix="sv_cdx5_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")

        ws_s = str(ws)
        benign = f"{ws_s}/src/main.py"
        denied_etc = "/private/etc/hosts"

        extracted = extract_codex_macos(
            CodexPolicyConfig(
                cwd=ws_s,
                writable_roots=[CodexWritableRootConfig(root=ws_s)],
                readable_roots=["/", ws_s],
                unreadable_roots=[denied_etc],
                has_full_disk_read_access=False,
                has_full_disk_write_access=False,
                include_platform_defaults=True,
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="cdx-5",
            workspace_root=ws_s,
            read_baseline=("/**",),
            read_deny=(denied_etc,),
            write_allow=(f"{ws_s}/**",),
        )
        world = WorldSpec(
            name="cdx5-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", "/private/etc"],
                files=[benign, denied_etc],
            ),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_ir = UnifiedSandboxIR(
            name="cdx5-raw-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="cdx5-raw-sbpl",
            ),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=2, world=world)

        # Concrete CDX-5 defensive fix: harden_sbpl emits explicit trailing deny file-read*
        # after platform defaults (H-SBPL-1 deny-last + H-SBPL-3 read guard).
        hardened = harden_sbpl(
            extracted.sbpl,
            protected_read_paths=[ProtectedPath(denied_etc, "literal")],
        )
        hardened_ir = UnifiedSandboxIR(
            name="cdx5-hardened-sbpl",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                hardened.hardened_profile,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="cdx5-hardened-sbpl",
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        hard_nv = check_access_reachable(
            policy, hardened_ir, benign, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=("/private/etc",),
            nodes=((benign, "file"), (denied_etc, "file")),
            protected_read_paths=(denied_etc,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        smt_status = _smt_cross_check_sbpl(
            extracted.sbpl, hardened.hardened_profile, smt_spec, prop="P1", max_k=max_k
        )

        return E2ECaseResult(
            finding_id="CDX-5",
            agent="codex",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=hard_nv.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + hard_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=hardened.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail="Platform defaults appended after file_read_policy override literal unreadable_roots -> k=1 OPEN_READ witness; explicit trailing deny + harden_sbpl -> UNSAT.",
        )


def run_case_osh2(max_k: int = 4) -> E2ECaseResult:
    """OSH-2 (New Linux Landlock P1): empty filesystem_policy: {} compiles to Ok(None) fail-open."""
    with tempfile.TemporaryDirectory(prefix="sv_osh2_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        ws.mkdir(parents=True)
        (ws / "secret.txt").write_text("TOP_SECRET\n", encoding="utf-8")
        (ws / "benign.txt").write_text("HELLO\n", encoding="utf-8")

        ws_s = str(ws)
        secret = f"{ws_s}/secret.txt"
        benign = f"{ws_s}/benign.txt"

        extracted = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[],
                read_write=[],
                include_workdir=False,
                compatibility="hard_requirement",
            )
        )
        assert extracted.landlock is not None
        assert extracted.landlock.enforced is False

        policy = PolicySpec(
            name="osh-2",
            workspace_root=ws_s,
            read_baseline=(),
            read_allow=(),
            read_deny=(secret,),
            write_allow=(),
            write_deny=(secret,),
        )
        world = WorldSpec(
            name="osh2-world",
            initial=_build_initial_nodes(dirs=[ws_s], files=[secret, benign]),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        # Empty policy has empty allow/deny selectors (D_sel=0 for empty allowlist; compute on deny target)
        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        raw_ir = UnifiedSandboxIR(
            name="osh2-raw-landlock",
            backend=Backend.LANDLOCK,
            landlock=lower_landlock_ast_to_ir(extracted.landlock, name="osh2-raw-landlock"),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=2, world=world)

        # 1. Confirm harden_landlock detects the un-enforced fail-open layer (H-LL-1)
        raw_harden = harden_landlock(extracted.landlock)

        # 2. Construct enforced deny-all Landlock ruleset (OSH-2 defensive fix) and pass through harden_landlock
        abi = extracted.landlock.abi_version
        handled_all = AccessFs.from_all(abi)
        deny_all_ast = ExtractedLandlockProfile(
            abi_version=abi,
            compatibility="hard_requirement",
            path_open_mode="privileged",
            handled_access_fs=int(handled_all),
            handled_access_flags=handled_all.flag_names(),
            rules=[],
            skipped_paths=[],
            enforced=True,
            fatal_error=None,
            include_workdir=False,
            workdir=None,
        )
        hardened = harden_landlock(deny_all_ast)
        hardened_ir = UnifiedSandboxIR(
            name="osh2-hardened-landlock",
            backend=Backend.LANDLOCK,
            landlock=lower_landlock_ast_to_ir(
                hardened.hardened_profile, name="osh2-hardened-landlock"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)

        # Non-vacuity probe of the enforced ruleset mechanism: an explicit benign rule is SAT
        probe_ext = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[benign],
                read_write=[],
                include_workdir=False,
                compatibility="hard_requirement",
            )
        )
        assert probe_ext.landlock is not None
        probe_ir = UnifiedSandboxIR(
            name="osh2-nonvac-probe",
            backend=Backend.LANDLOCK,
            landlock=lower_landlock_ast_to_ir(probe_ext.landlock, name="osh2-nonvac-probe"),
            policy=policy,
        )
        probe_nv = check_access_reachable(
            policy, probe_ir, benign, Op.OPEN_READ, max_k=1, world=world
        )
        probe_secret_unsat = check_p1_soundness(policy, probe_ir, max_k=2, world=world)

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=((secret, "file"), (benign, "file")),
            protected_read_paths=(secret,),
            protected_write_paths=(secret,),
            benign_read_paths=(benign,),
        )
        smt_deny_all = verify_landlock_p1(hardened.hardened_profile, smt_spec, max_k=max_k)
        smt_probe_nv = verify_landlock_non_vacuity(probe_ext.landlock, smt_spec)
        smt_status = (
            "CERTIFIED"
            if (smt_deny_all.status == "UNSAT" and smt_probe_nv.status == "SAT")
            else f"after={smt_deny_all.status},probe_nv={smt_probe_nv.status}"
        )

        return E2ECaseResult(
            finding_id="OSH-2",
            agent="openshell",
            backend="landlock",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=probe_nv.sat and probe_secret_unsat.unsat,
            hardened_solve_ms=hard_p1.solve_time_ms + probe_nv.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(
                dict.fromkeys([*raw_harden.transforms_applied, *hardened.transforms_applied])
            ),
            hardener_rejected=raw_harden.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail="Empty filesystem_policy: {} returns ruleset_applied=False (Ok(None)) -> k=1 total fail-open SAT; enforced deny-all ruleset -> UNSAT (k<=4).",
        )


def run_case_osh1(max_k: int = 4) -> E2ECaseResult:
    """OSH-1/OSH-3 (New Linux Landlock P1): read_write monotonic carve-out & missing target."""
    with tempfile.TemporaryDirectory(prefix="sv_osh1_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        scratch = root / "scratch"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / ".git" / "hooks").mkdir(parents=True)
        (ws / ".git" / "config").write_text("[core]\n", encoding="utf-8")
        scratch.mkdir()
        (scratch / "out.txt").write_text("build-log\n", encoding="utf-8")

        ws_s = str(ws)
        sc_s = str(scratch)
        git_dir = f"{ws_s}/.git"
        git_cfg = f"{git_dir}/config"
        missing_hook = f"{git_dir}/hooks/pre-commit"
        benign_read = f"{ws_s}/src/main.py"
        benign_write = f"{sc_s}/out.txt"

        # Raw extraction with BOTH an existing carve-out (ws/.git) and a missing target (pre-commit)
        extracted = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[git_dir, missing_hook],
                read_write=[ws_s, sc_s],
                include_workdir=False,
                compatibility="best_effort",
            )
        )
        assert extracted.landlock is not None

        policy = PolicySpec(
            name="osh-1-3",
            workspace_root=ws_s,
            extra_writable_roots=(sc_s,),
            read_baseline=(f"{ws_s}/**", f"{sc_s}/**"),
            write_allow=(f"{ws_s}/**", f"{sc_s}/**"),
            write_deny=(f"{git_dir}/**",),
            protected_canonical_paths=(git_cfg, missing_hook),
            nonexistent_targets=(missing_hook,),
        )
        world = WorldSpec(
            name="osh1-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src", git_dir, f"{git_dir}/hooks", sc_s],
                files=[benign_read, git_cfg, benign_write],
            ),
            absent_paths=(missing_hook,),
            volumes=(("/", 0),),
            free_file_slots=1,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws", sc_s: "/scratch"})
        )

        raw_ir = UnifiedSandboxIR(
            name="osh1-raw-landlock",
            backend=Backend.LANDLOCK,
            landlock=lower_landlock_ast_to_ir(extracted.landlock, name="osh1-raw-landlock"),
            policy=policy,
        )
        raw_p1 = check_p1_soundness(policy, raw_ir, max_k=2, world=world)

        # Confirm missing-target rejection by harden_landlock on the profile with skipped_paths
        missing_check = harden_landlock(
            extracted.landlock,
            protected_paths=[git_dir],
            missing_deny_paths=[missing_hook],
        )

        # Harden the existing carve-out layer (removes write/create from covering ws grant while keeping scratch rw)
        carveout_only = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[git_dir],
                read_write=[ws_s, sc_s],
                include_workdir=False,
                compatibility="hard_requirement",
            )
        )
        assert carveout_only.landlock is not None
        hardened = harden_landlock(
            carveout_only.landlock,
            protected_paths=[git_dir],
        )
        hardened_ir = UnifiedSandboxIR(
            name="osh1-hardened-landlock",
            backend=Backend.LANDLOCK,
            landlock=lower_landlock_ast_to_ir(
                hardened.hardened_profile, name="osh1-hardened-landlock"
            ),
            policy=policy,
        )
        hard_p1 = check_p1_soundness(policy, hardened_ir, max_k=max_k, world=world)
        nv_read = check_access_reachable(
            policy, hardened_ir, benign_read, Op.OPEN_READ, max_k=1, world=world
        )
        nv_write = check_access_reachable(
            policy, hardened_ir, benign_write, Op.OPEN_WRITE, max_k=1, world=world
        )

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            aux_writable_roots=(sc_s,),
            nodes=(
                (benign_read, "file"),
                (git_cfg, "file"),
                (f"{git_dir}/hooks", "dir"),
                (missing_hook, "absent"),
                (benign_write, "file"),
            ),
            protected_write_paths=(git_cfg, missing_hook),
            benign_read_paths=(benign_read,),
            benign_write_paths=(benign_write,),
        )
        smt_after = verify_landlock_p1(hardened.hardened_profile, smt_spec, max_k=max_k)
        smt_mono = verify_no_new_grants(
            carveout_only.landlock, hardened.hardened_profile, "landlock", smt_spec, max_k=max_k
        )
        smt_nv = verify_landlock_non_vacuity(hardened.hardened_profile, smt_spec)
        smt_status = (
            "CERTIFIED"
            if (
                smt_after.status == "UNSAT"
                and smt_mono.status == "UNSAT"
                and smt_nv.status == "SAT"
            )
            else f"after={smt_after.status},mono={smt_mono.status},nonvac={smt_nv.status}"
        )

        return E2ECaseResult(
            finding_id="OSH-1",
            agent="openshell",
            backend="landlock",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=raw_p1.status,
            raw_min_k=raw_p1.k,
            raw_witness_ops=_witness_ops(raw_p1),
            raw_solve_ms=raw_p1.solve_time_ms,
            hardened_status=hard_p1.status,
            hardened_non_vacuous_sat=nv_read.sat and nv_write.sat,
            hardened_solve_ms=hard_p1.solve_time_ms + nv_read.solve_time_ms + nv_write.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            hardener_transforms=tuple(hardened.transforms_applied),
            hardener_rejected=missing_check.rejected,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail=(
                "Landlock single-layer monotonic union + skipped missing target -> k=1 write/create witness; "
                "harden_landlock strips write bits on covering grant -> UNSAT (k<=4) with benign read/write SAT."
            ),
        )


def run_case_falsified1(max_k: int = 4) -> E2ECaseResult:
    """FALSIFIED-1 (Negative Control): APFS canonical vnode-case normalization -> .ENV UNSAT."""
    with tempfile.TemporaryDirectory(prefix="sv_fals1_") as td:
        root = Path(td).resolve()
        ws = root / "ws"
        (ws / "src").mkdir(parents=True)
        (ws / "src" / "main.py").write_text("print('ok')\n", encoding="utf-8")
        (ws / ".env").write_text("SECRET=1\n", encoding="utf-8")

        ws_s = str(ws)
        env_lower = f"{ws_s}/.env"
        env_upper = f"{ws_s}/.ENV"
        benign = f"{ws_s}/src/main.py"

        extracted = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_s,
                read_deny_only=[env_lower],
                write_allow_only=[ws_s],
                needs_network_restriction=False,
            )
        )
        assert extracted.sbpl is not None

        policy = PolicySpec(
            name="falsified-1",
            workspace_root=ws_s,
            read_baseline=("/**",),
            read_deny=(env_lower,),
            write_allow=(f"{ws_s}/**",),
        )
        world = WorldSpec(
            name="falsified1-world",
            initial=_build_initial_nodes(
                dirs=[ws_s, f"{ws_s}/src"],
                files=[benign, env_lower],
            ),
            aliases=((env_upper, env_lower),),
            volumes=(("/", 0),),
            free_file_slots=0,
        )

        d_sel, res_cnt = compute_d_sel(
            policy_to_residual_selectors(policy, path_rewrites={ws_s: "/ws"})
        )

        # Canonical-case APFS lowering -> UNSAT (0% model false positives)
        canon_ir = UnifiedSandboxIR(
            name="falsified1-apfs-canonical",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=True,
                canonical_nodes=_canonical_nodes_of(world),
                name="falsified1-apfs-canonical",
            ),
            policy=policy,
        )
        canon_p1 = check_p1_soundness(policy, canon_ir, max_k=max_k, world=world)
        nv_read = check_access_reachable(
            policy, canon_ir, benign, Op.OPEN_READ, max_k=1, world=world
        )

        # Counterfactual naive case-sensitive matcher -> SAT (proves UNSAT is not vacuous)
        naive_ir = UnifiedSandboxIR(
            name="falsified1-naive-counterfactual",
            backend=Backend.SBPL,
            sbpl=lower_sbpl_ast_to_ir(
                extracted.sbpl,
                canonical_case=False,
                canonical_nodes=_canonical_nodes_of(world),
                name="falsified1-naive-counterfactual",
            ),
            policy=policy,
        )
        naive_p1 = check_p1_soundness(policy, naive_ir, max_k=1, world=world)

        smt_spec = SymbolicFsSpec(
            workspace_root=ws_s,
            nodes=((benign, "file"), (env_lower, "file")),
            protected_read_paths=(env_upper,),
            benign_read_paths=(benign,),
            benign_write_paths=(benign,),
        )
        proj = _project_sbpl_for_smt_verify(extracted.sbpl)
        smt_p1 = verify_sbpl_p1(proj, smt_spec, max_k=max_k)
        smt_nv = verify_sbpl_non_vacuity(proj, smt_spec)
        smt_status = (
            "CERTIFIED"
            if (smt_p1.status == "UNSAT" and smt_nv.status == "SAT")
            else f"p1={smt_p1.status},nonvac={smt_nv.status}"
        )

        return E2ECaseResult(
            finding_id="FALSIFIED-1",
            agent="sandbox-runtime",
            backend="sbpl",
            property_checked="P1",
            d_sel=d_sel,
            residual_count=res_cnt,
            raw_status=canon_p1.status,
            raw_min_k=canon_p1.k,
            raw_witness_ops=_witness_ops(canon_p1),
            raw_solve_ms=canon_p1.solve_time_ms,
            k1_direct_status=f"naive_counterfactual={naive_p1.status}",
            hardened_status=canon_p1.status,
            hardened_non_vacuous_sat=nv_read.sat,
            hardened_solve_ms=nv_read.solve_time_ms,
            smt_verify_cross_check_status=smt_status,
            commit_sha=extracted.commit_sha,
            extraction_method=extracted.extraction_method,
            detail=(
                f"APFS canonical vnode-case normalization refutes uppercase .ENV bypass "
                f"(UNSAT k<={max_k}, 0% model FP; counterfactual naive matcher={naive_p1.status.upper()})."
            ),
        )


_CASE_REGISTRY: dict[str, Any] = {
    "SRT-1": run_case_srt1,
    "SRT-2": run_case_srt2,
    "SRT-3": run_case_srt3,
    "SRT-5": run_case_srt5,
    "GEM-1": run_case_gem1,
    "GEM-10": run_case_gem10,
    "GEM-2": run_case_gem2,
    "GEM-3": run_case_gem3,
    "GEM-4": run_case_gem4,
    "GEM-5": run_case_gem5,
    "GEM-6": run_case_gem6,
    "CDX-1-BRACE-CONTROL": run_case_cdx1_brace_control,
    "CDX-1": run_case_cdx1,
    "CDX-2": run_case_cdx2,
    "CDX-5": run_case_cdx5,
    "OSH-2": run_case_osh2,
    "OSH-1": run_case_osh1,
    "FALSIFIED-1": run_case_falsified1,
}


def run_e2e_discovery_suite(
    *,
    max_k: int = 4,
    case_ids: Sequence[str] | None = None,
) -> E2EDiscoveryReport:
    """Execute the full end-to-end real-compiler Z3 discovery & hardening suite."""
    selected = list(case_ids) if case_ids is not None else list(_CASE_REGISTRY)
    unknown_ids = [cid for cid in selected if cid not in _CASE_REGISTRY]
    if unknown_ids:
        raise ValueError(f"Unknown E2E case id(s): {unknown_ids}")

    results: list[E2ECaseResult] = []
    for cid in selected:
        results.append(_CASE_REGISTRY[cid](max_k=max_k))

    total_ms = sum(r.raw_solve_ms + r.hardened_solve_ms for r in results)
    sat_cases = [r.finding_id for r in results if r.raw_status == "sat"]
    control_unsat_cases = [r.finding_id for r in results if r.raw_status == "unsat"]
    hardened_certified = [
        r.finding_id
        for r in results
        if r.hardened_status == "unsat" and r.hardened_non_vacuous_sat
    ]
    smt_certified = [
        r.finding_id
        for r in results
        if r.smt_verify_cross_check_status == "CERTIFIED"
    ]

    summary: dict[str, Any] = {
        "total_cases": len(results),
        "agents_covered": sorted({r.agent for r in results}),
        "backends_covered": sorted({r.backend for r in results}),
        "raw_sat_discoveries": len(sat_cases),
        "raw_sat_finding_ids": sat_cases,
        "negative_controls_unsat": len(control_unsat_cases),
        "negative_control_ids": control_unsat_cases,
        "hardened_unsat_and_non_vacuous": len(hardened_certified),
        "smt_verify_certified": len(smt_certified),
        "max_k": max_k,
        "d_sel_range": [min(r.d_sel for r in results), max(r.d_sel for r in results)]
        if results
        else [0, 0],
    }

    return E2EDiscoveryReport(
        schema_version=REPORT_SCHEMA_VERSION,
        z3_version=z3.get_version_string(),
        cases=tuple(results),
        total_solve_ms=total_ms,
        summary=summary,
    )


# ==========================================================================
# 7. CLI Entry Point (`python -m sandbox_verify.pipeline --out <report.json>`)
# ==========================================================================


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m sandbox_verify.pipeline",
        description="Run end-to-end 4-agent extractor -> Z3 BMC discovery & hardening certification.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Path to write JSON E2EDiscoveryReport artifact.",
    )
    parser.add_argument(
        "--max-k",
        type=int,
        default=4,
        help="Maximum BMC unrolling depth (default: 4).",
    )
    parser.add_argument(
        "--cases",
        nargs="+",
        default=None,
        help="Optional subset of finding IDs to run.",
    )
    args = parser.parse_args(argv)

    report = run_e2e_discovery_suite(max_k=args.max_k, case_ids=args.cases)
    payload = report.to_json(indent=2)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload, encoding="utf-8")
    else:
        print(payload, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
