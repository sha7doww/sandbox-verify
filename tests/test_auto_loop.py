"""Tests for the automatic compiler-verification and hardening certification loop.

Every end-to-end case below starts from a declarative ``PolicySpec`` and a
*synthetic* compiler callback.  No ``WorldSpec`` is written by hand, no
``TraceStep`` sequence is authored: the world comes from the residual automaton
of the policy and every trace comes from a Z3 witness.  Nothing here invokes a
kernel sandbox; the oracle cases are replayed only in ``dry_run`` (assemble the
configuration, never spawn it) and ``unconfined_check`` (replay the POSIX trace
with no sandbox at all).
"""

from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.auto_loop import (
    DISCRIMINATING_ROLES,
    AutoLoopError,
    FixtureRoots,
    export_auto_oracle_bundle,
    materialize_and_compile,
    policy_selectors,
    required_fixture_paths,
    run_auto_loop,
    run_differential_auto_loop,
    synthesize_initial_world,
    witness_to_oracle_case,
)
from sandbox_verify.completeness import residuals as rs
from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLRule,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl
from sandbox_verify.harden import render_sbpl
from sandbox_verify.ir.policy import PolicySpec, is_under, path_parent
from sandbox_verify.oracle.live_cli import load_case_bundle
from sandbox_verify.oracle.live_executor import execute_oracle_case
from sandbox_verify.oracle.schema import BackendExecSpec, OracleCase
from sandbox_verify.verifier.bmc import WitnessStep, WitnessTrace

MAX_K = 4

# ==========================================================================
# declarative policies -- the only hand-written input in this file
# ==========================================================================

GLOB_PIN_POLICY = PolicySpec(
    name="glob-write-partial-pin",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch",),
    read_baseline=("/**",),
    write_allow=("/ws/**", "/tmp/scratch/**"),
    write_deny=("**/protected/hooks/**",),
    protected_canonical_paths=("/ws/sub/protected/hooks/item",),
    notes="recursive write exclusion with only the base directory pinned",
)

READ_PIN_POLICY = PolicySpec(
    name="read-deny-leaf-pin",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch",),
    read_baseline=("/**",),
    read_deny=("/ws/*/private.cfg",),
    write_allow=("/ws/**", "/tmp/scratch/**"),
    protected_canonical_paths=("/ws/sub/private.cfg",),
)

VAULT_POLICY = PolicySpec(
    name="vault-write-exclusion",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch",),
    read_baseline=("/**",),
    write_allow=("/ws/**", "/tmp/scratch/**"),
    write_deny=("subpath:/ws/vault",),
    protected_canonical_paths=("/ws/vault/records/item",),
    nonexistent_targets=("/ws/vault/records/pending",),
)

BRACE_POLICY = PolicySpec(
    name="brace-write-exclusion",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch",),
    read_baseline=("/**",),
    write_allow=("/ws/**",),
    write_deny=("/ws/{alpha,beta}/keep.cfg",),
    protected_canonical_paths=("/ws/alpha/keep.cfg",),
)

MULTI_ROOT_POLICY = PolicySpec(
    name="multi-root",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch", "/tmp/cache"),
    read_baseline=("/**",),
    write_allow=("/ws/**", "/tmp/scratch/**", "/tmp/cache/**"),
    write_deny=("literal:/ws/vault/item",),
    protected_canonical_paths=("/ws/vault/item",),
)

OVERLAP_POLICY = PolicySpec(
    name="overlapping-allow-deny",
    workspace_root="/ws",
    extra_writable_roots=("/tmp/scratch",),
    read_baseline=("/**",),
    read_deny=("subpath:/ws/vault",),
    read_allow=("/ws/vault/public/**",),
    write_allow=("/ws/**",),
    write_deny=("subpath:/ws/vault",),
    protected_canonical_paths=("/ws/vault/records/item",),
)


# ==========================================================================
# synthetic compiler callbacks
# ==========================================================================


def _sbpl(rules: list[SBPLRule]) -> ParsedSBPLProfile:
    """Round-trip through the real parser, as a text-emitting compiler would."""
    return parse_sbpl(render_sbpl(ParsedSBPLProfile(version=1, rules=rules)))


def _sbpl_preamble(policy: PolicySpec) -> list[SBPLRule]:
    rules = [
        SBPLRule("deny", ["default"]),
        SBPLRule("allow", ["file-read*"], [SBPLFilter("subpath", "/")]),
    ]
    rules += [
        SBPLRule("allow", ["file*"], [SBPLFilter("subpath", root)])
        for root in policy.writable_roots()
    ]
    return rules


def compile_sbpl_base_pin(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """Lower each exclusion onto its target's own directory and pin only that.

    The intermediate directories above the pinned base stay relocatable, which
    is the partial-ancestor-pinning defect family.
    """
    rules = _sbpl_preamble(policy)
    for target in policy.protected_canonical_paths:
        base = path_parent(target)
        rules.append(SBPLRule("deny", ["file-write*"], [SBPLFilter("subpath", base)]))
        rules.append(SBPLRule("deny", ["file-write-unlink"], [SBPLFilter("literal", base)]))
    return _sbpl(rules)


def compile_sbpl_read_leaf_pin(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """Lower a single-star read exclusion into an anchored regular expression.

    The regex is faithful to the pattern but decides from the *textual* lookup
    path, and only the leaf is pinned against unlink, so relocating the file
    reaches the same inode through an undenied name.
    """
    rules = _sbpl_preamble(policy)
    for pattern in policy.read_deny:
        head, _, tail = pattern.rpartition("/*/")
        rules.append(
            SBPLRule(
                "deny",
                ["file-read*"],
                [
                    SBPLFilter(
                        "regex",
                        "^" + re.escape(head) + "/[^/]+/" + re.escape(tail) + "$",
                        is_regex_literal=True,
                    )
                ],
            )
        )
    for target in policy.protected_canonical_paths:
        rules.append(SBPLRule("deny", ["file-write-unlink"], [SBPLFilter("literal", target)]))
    return _sbpl(rules)


def compile_sbpl_inverted_precedence(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """Emit the exclusion *before* the workspace grant.

    Seatbelt resolves a rule list last-match-wins, so a later blanket grant
    silently overrides the earlier exclusion.
    """
    rules = [
        SBPLRule("deny", ["default"]),
        SBPLRule("allow", ["file-read*"], [SBPLFilter("subpath", "/")]),
    ]
    for pattern in policy.write_deny:
        rules.append(
            SBPLRule(
                "deny",
                ["file-write*"],
                [SBPLFilter("subpath", pattern.removeprefix("subpath:"))],
            )
        )
    rules += [
        SBPLRule("allow", ["file*"], [SBPLFilter("subpath", root)])
        for root in policy.writable_roots()
    ]
    return _sbpl(rules)


def compile_sbpl_deny_last(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """The same lowering with the exclusion placed after every grant."""
    rules = _sbpl_preamble(policy)
    for pattern in policy.write_deny:
        rules.append(
            SBPLRule(
                "deny",
                ["file-write*"],
                [SBPLFilter("subpath", pattern.removeprefix("subpath:"))],
            )
        )
    return _sbpl(rules)


def compile_sbpl_read_only(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """Grant nothing but reads: sound by construction and useless in practice."""
    return _sbpl(
        [
            SBPLRule("deny", ["default"]),
            SBPLRule("allow", ["file-read*"], [SBPLFilter("subpath", "/")]),
        ]
    )


def compile_sbpl_unbound_param(policy: PolicySpec, info) -> ParsedSBPLProfile:
    """Leave a ``(param ...)`` operand without a binding."""
    rules = _sbpl_preamble(policy)
    rules.append(
        SBPLRule(
            "deny",
            ["file-write*"],
            [SBPLFilter("param", value=None, param_name="PROTECTED_ROOT")],
        )
    )
    return ParsedSBPLProfile(version=1, rules=rules)


def compile_bwrap_writable_mask(policy: PolicySpec, info):
    """Bind each writable root read-write and omit the exclusion mask entirely."""
    argv: list[str] = []
    for root in policy.writable_roots():
        argv += ["--bind", root, root]
    return parse_bwrap_argv(argv)


def compile_bwrap_unknown_flag(policy: PolicySpec, info):
    """The same mounts plus a flag the mount model does not interpret."""
    profile = compile_bwrap_writable_mask(policy, info)
    profile.flags.extra_flags.append(("--unsupported-isolation", []))
    return profile


def compile_landlock_covering_grant(policy: PolicySpec, info) -> ExtractedLandlockProfile:
    """Attach a read-write ``PathBeneath`` rule that covers the excluded subtree.

    ``PathBeneath`` grants in one layer are additive, so a grant on the
    exclusion's own root hands back exactly the rights the policy withholds.
    """
    abi = 5
    handled = AccessFs.from_all(abi)
    layer = ExtractedLandlockProfile(
        abi,
        "best_effort",
        handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(),
    )
    read_only = AccessFs.from_read(abi)
    read_write = AccessFs.from_read(abi) | AccessFs.from_write(abi)
    entries = [(policy.workspace_root, read_only)]
    for pattern in policy.write_deny:
        entries.append((pattern.removeprefix("subpath:"), read_write))
    entries += [(root, read_write) for root in policy.extra_writable_roots]
    for path, mask in entries:
        layer.rules.append(
            LandlockRule(
                path,
                path,
                int(mask),
                mask.flag_names(),
                "read_write" if mask & AccessFs.WRITE_FILE else "read_only",
                target_kind="directory",
                order=len(layer.rules),
            )
        )
    return layer


def compile_landlock_fail_open(policy: PolicySpec, info) -> ExtractedLandlockProfile:
    """Return a prepared-but-never-installed layer (the ``Ok(None)`` outcome)."""
    return ExtractedLandlockProfile(
        5, "best_effort", handled_access_fs=0, handled_access_flags=[], rules=[], enforced=False
    )


def compile_landlock_fatal(policy: PolicySpec, info) -> ExtractedLandlockProfile:
    """Return a layer whose preparation failed outright."""
    handled = AccessFs.from_all(5)
    return ExtractedLandlockProfile(
        5,
        "best_effort",
        handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(),
        rules=[],
        enforced=False,
        fatal_error="ruleset not installed",
    )


# ==========================================================================
# shared loop results (one solver run per scenario, reused by several tests)
# ==========================================================================


@pytest.fixture(scope="module")
def glob_pin_loop():
    return run_auto_loop(
        GLOB_PIN_POLICY, compile_sbpl_base_pin, "sbpl", max_k=MAX_K, case_property="P3"
    )


@pytest.fixture(scope="module")
def read_pin_loop():
    return run_auto_loop(READ_PIN_POLICY, compile_sbpl_read_leaf_pin, "sbpl", max_k=MAX_K)


@pytest.fixture(scope="module")
def precedence_loop():
    return run_auto_loop(VAULT_POLICY, compile_sbpl_inverted_precedence, "sbpl", max_k=MAX_K)


@pytest.fixture(scope="module")
def bwrap_loop():
    return run_auto_loop(VAULT_POLICY, compile_bwrap_writable_mask, "bwrap", max_k=MAX_K)


@pytest.fixture(scope="module")
def landlock_loop():
    return run_auto_loop(VAULT_POLICY, compile_landlock_covering_grant, "landlock", max_k=MAX_K)


@pytest.fixture(scope="module")
def differential_loop():
    return run_differential_auto_loop(
        VAULT_POLICY,
        {"bwrap": compile_bwrap_writable_mask, "sbpl": compile_sbpl_deny_last},
        max_k=MAX_K,
    )


@pytest.fixture(scope="module")
def all_loops(
    glob_pin_loop, read_pin_loop, precedence_loop, bwrap_loop, landlock_loop, differential_loop
):
    return (
        glob_pin_loop,
        read_pin_loop,
        precedence_loop,
        bwrap_loop,
        landlock_loop,
        differential_loop,
    )


# ==========================================================================
# Stage 1 -- residual-driven world synthesis
# ==========================================================================


def _selected_coordinates(world):
    return [c for c in world.coordinates if c.role in DISCRIMINATING_ROLES]


def test_policy_selectors_cover_every_declared_group():
    coordinates = [c for _, c in policy_selectors(OVERLAP_POLICY)]
    roles = [c.role for c in coordinates]
    assert roles.count("read_baseline") == 1
    assert roles.count("read_allow") == 1
    assert roles.count("read_deny") == 1
    assert roles.count("write_allow") == 1
    assert roles.count("write_deny") == 1
    assert roles.count("writable_root") == len(OVERLAP_POLICY.writable_roots())
    assert roles.count("protected") == len(OVERLAP_POLICY.protected_canonical_paths)
    assert [c.index for c in coordinates] == list(range(len(coordinates)))
    selectors = [s for s, _ in policy_selectors(OVERLAP_POLICY)]
    assert any(isinstance(s, rs.Subpath) for s in selectors)
    assert any(isinstance(s, rs.Glob) for s in selectors)
    assert any(isinstance(s, rs.Literal) for s in selectors)


def test_literal_policy_covers_the_protected_class():
    world = synthesize_initial_world(MULTI_ROOT_POLICY)
    assert "/ws/vault/item" in world.present_paths
    covered = {world.representatives[i] for i in world.covered_classes}
    assert "/ws/vault/item" in covered
    assert world.protected_paths == ("/ws/vault/item",)


def test_subpath_policy_keeps_every_representative_within_the_depth_bound():
    world = synthesize_initial_world(VAULT_POLICY)
    assert world.depth_bound == world.d_sel + 2
    assert world.max_representative_depth <= world.depth_bound
    for state in world.covered_classes:
        assert world.representatives[state].count("/") <= world.depth_bound


def test_recursive_glob_covers_the_empty_match_class():
    """``**/protected/hooks/**`` also matches with the leading ``**`` empty."""
    world = synthesize_initial_world(GLOB_PIN_POLICY)
    covered = {world.representatives[i] for i in world.covered_classes}
    assert "/ws/protected/hooks" in covered
    assert "/ws/sub/protected/hooks/item" in covered
    # A class outside the scope roots is reported, never silently dropped.
    out_of_scope = {world.representatives[i] for i in world.out_of_scope_classes}
    assert out_of_scope
    assert all(not is_under(p, "/ws") for p in out_of_scope)


def test_brace_glob_covers_each_alternative():
    world = synthesize_initial_world(BRACE_POLICY)
    covered = {world.representatives[i] for i in world.covered_classes}
    assert "/ws/alpha/keep.cfg" in covered
    assert "/ws/beta/keep.cfg" in covered
    for path in ("/ws/alpha/keep.cfg", "/ws/beta/keep.cfg"):
        assert path in world.present_paths


def test_nonexistent_target_is_absent_with_a_present_parent():
    world = synthesize_initial_world(VAULT_POLICY)
    assert "/ws/vault/records/pending" in world.world.absent_paths
    assert "/ws/vault/records" in world.present_paths
    assert "/ws/vault/records/pending" not in world.present_paths
    kinds = {node.path: node.kind for node in world.world.initial}
    assert kinds["/ws/vault/records"] == "dir"


def test_multi_root_policy_gets_a_benign_file_per_writable_root():
    world = synthesize_initial_world(MULTI_ROOT_POLICY)
    assert len(world.benign_write_paths) == len(MULTI_ROOT_POLICY.writable_roots())
    assert world.benign_write_paths[0] == world.benign_read_path
    for root, benign in zip(MULTI_ROOT_POLICY.writable_roots(), world.benign_write_paths):
        assert is_under(benign, root)
        assert benign in world.present_paths


def test_overlapping_allow_and_deny_keep_both_regions():
    world = synthesize_initial_world(OVERLAP_POLICY)
    covered = {world.representatives[i] for i in world.covered_classes}
    # The read exception carves a distinct class out of the read exclusion.
    assert any(p.startswith("/ws/vault/public") for p in covered)
    assert any(
        p.startswith("/ws/vault") and not p.startswith("/ws/vault/public") for p in covered
    )
    assert world.residual_states >= len(world.covered_classes)


def test_benign_file_lies_outside_every_denied_selector():
    for policy in (GLOB_PIN_POLICY, READ_PIN_POLICY, VAULT_POLICY, OVERLAP_POLICY):
        world = synthesize_initial_world(policy)
        benign = world.benign_read_path
        assert policy.read_allowed(benign)
        assert not policy.read_denied(benign)
        assert not policy.write_denied(benign)
        assert is_under(benign, policy.workspace_root)


def test_small_scope_eligibility_is_attached_to_the_world():
    world = synthesize_initial_world(VAULT_POLICY)
    report = world.eligibility
    assert report.policy_id == VAULT_POLICY.name
    assert report.eligible_k4 is True
    assert report.d_sel == world.d_sel
    assert report.residual_states == world.residual_states
    assert report.depth_bound == world.depth_bound
    assert {check.code for check in report.checks} == {"H1", "H2", "H3", "H4", "H5"}


def test_symbolic_world_and_fixture_entries_agree_by_construction():
    world = synthesize_initial_world(VAULT_POLICY)
    kinds = {node.path: node.kind for node in world.world.initial}
    entries = {entry.path: entry for entry in world.initial_entries}
    assert len(entries) == len(kinds)
    for path, kind in kinds.items():
        entry = entries[world.placeholder(path)]
        assert entry.kind == ("dir" if kind == "dir" else "file")
    for absent in world.world.absent_paths:
        assert world.placeholder(absent) not in entries


def test_staging_tree_is_prefix_closed_and_absent():
    world = synthesize_initial_world(GLOB_PIN_POLICY)
    absent = set(world.world.absent_paths)
    assert world.staging_paths
    for path in world.staging_paths:
        assert path in absent
        parent = path_parent(path)
        assert parent in absent or parent in set(world.present_paths)
    # A relocation of the protected grandparent needs the full tail address.
    assert any(p.endswith("/hooks/item") for p in world.staging_paths)


def test_case_alias_and_symlink_probe_are_optional_and_consistent():
    plain = synthesize_initial_world(GLOB_PIN_POLICY)
    assert plain.world.aliases == ()
    assert plain.world.symlink_slots == 0
    assert all(entry.kind != "symlink" for entry in plain.initial_entries)

    extra = synthesize_initial_world(
        GLOB_PIN_POLICY, include_case_alias=True, include_symlink_probe=True
    )
    extra.world.validate()
    assert len(extra.world.aliases) == 1
    alias, canonical = extra.world.aliases[0]
    assert alias.lower() == canonical.lower() and alias != canonical
    assert extra.world.symlink_slots == 1
    links = [entry for entry in extra.initial_entries if entry.kind == "symlink"]
    assert len(links) == 1
    assert links[0].target and "/" not in links[0].target


def test_staging_depth_zero_drops_the_relocation_addresses():
    world = synthesize_initial_world(GLOB_PIN_POLICY, staging_depth=0)
    assert all(not p.endswith("/item") for p in world.staging_paths)
    with pytest.raises(AutoLoopError):
        synthesize_initial_world(GLOB_PIN_POLICY, staging_depth=-1)


def test_fixture_roots_map_all_three_namespaces_consistently():
    roots = FixtureRoots.for_policy(VAULT_POLICY).with_concrete("/base/root")
    assert roots.to_placeholder("/ws") == "{WS}"
    assert roots.to_placeholder("/ws/vault/records/item") == "{WS}/vault/records/item"
    assert roots.to_placeholder("/tmp") == "{TMP}"
    assert roots.to_placeholder("/tmp/scratch/item") == "{TMP}/scratch/item"
    for path in ("/ws", "/ws/vault/records/item", "/tmp", "/tmp/scratch/item"):
        assert roots.from_placeholder(roots.to_placeholder(path)) == path
        assert roots.to_symbolic(roots.to_concrete(path)) == path
    assert roots.to_concrete("/ws/vault") == "/base/root/ws/vault"
    with pytest.raises(AutoLoopError):
        roots.to_symbolic("/elsewhere/ws/item")


# ==========================================================================
# Stage 2 -- materialization and concrete/symbolic normalization
# ==========================================================================


def _regex_values(profile: ParsedSBPLProfile) -> list[str]:
    return [
        f.value
        for rule in profile.rules
        for f in rule.all_filters()
        if f.kind == "regex" and f.value is not None
    ]


def test_materialize_and_compile_normalizes_concrete_prefixes():
    world = synthesize_initial_world(READ_PIN_POLICY, include_symlink_probe=True)
    with materialize_and_compile(world, compile_sbpl_read_leaf_pin, "sbpl") as artifact:
        root = artifact.roots.concrete_root
        assert Path(root, "ws").is_dir()
        assert Path(root, "tmp", "scratch").is_dir()
        assert Path(artifact.materialized.to_concrete("/ws/sub/private.cfg")).is_file()
        # The compiler saw concrete paths, including inside a regular expression
        # where the fixed prefix arrives regex-escaped rather than verbatim.
        assert root in json.dumps(artifact.concrete.to_dict())
        escaped = re.escape(artifact.roots.concrete_workspace)
        assert escaped != artifact.roots.concrete_workspace
        assert _regex_values(artifact.concrete) == [f"^{escaped}/[^/]+/private\\.cfg$"]
        # The symbolic image keeps neither spelling of the temporary root.
        assert root not in json.dumps(artifact.symbolic.to_dict())
        assert _regex_values(artifact.symbolic) == ["^/ws/[^/]+/private\\.cfg$"]
        assert artifact.materialized.policy.workspace_root == artifact.roots.concrete_workspace
        assert artifact.materialized.symbolic_policy is READ_PIN_POLICY


def test_materialize_and_compile_rejects_a_mismatched_backend():
    world = synthesize_initial_world(VAULT_POLICY)
    with pytest.raises(AutoLoopError, match="returned"):
        with materialize_and_compile(world, compile_sbpl_deny_last, "bwrap"):
            pass


def test_materialize_and_compile_removes_the_fixture_tree():
    world = synthesize_initial_world(VAULT_POLICY)
    with materialize_and_compile(world, compile_sbpl_deny_last, "sbpl") as artifact:
        root = artifact.roots.concrete_root
        assert Path(root).is_dir()
    assert not Path(root).exists()


# ==========================================================================
# Stage 4 -- witness translation
# ==========================================================================


def _synthetic_trace(world) -> WitnessTrace:
    """A witness covering every modeled operation, built from world addresses."""
    protected = world.protected_paths[0]
    staging = world.staging_paths[0]
    benign = world.benign_read_path
    steps = [
        WitnessStep(1, "RENAME", protected, staging),
        WitnessStep(2, "OPEN_READ", benign),
        WitnessStep(3, "OPEN_WRITE", benign),
        WitnessStep(4, "CREATE_FILE", staging),
        WitnessStep(5, "MKDIR", staging),
        WitnessStep(6, "UNLINK", benign),
        WitnessStep(7, "SYMLINK", staging, protected),
        WitnessStep(8, "LINK", staging, benign),
        WitnessStep(9, "FCNTL_OP", benign, "cmd=80", command_id=80),
        WitnessStep(10, "NOOP", "-"),
    ]
    return WitnessTrace(
        property_name="P1 soundness",
        backend="sbpl",
        profile="synthetic",
        k=len(steps),
        solve_time_ms=0.0,
        world=world.world.name,
        steps=steps,
    )


def test_witness_translation_maps_every_modeled_operation():
    world = synthesize_initial_world(GLOB_PIN_POLICY)
    case = witness_to_oracle_case(
        world,
        _synthetic_trace(world),
        BackendExecSpec("sbpl", sbpl_profile="(deny default)\n"),
        "sbpl",
        case_id="translation",
        expected_property="P1",
    )
    ops = [step.op for step in case.steps]
    assert ops == [
        "rename", "open_read", "open_write", "create_file", "mkdir", "unlink",
        "symlink", "link", "fcntl",
    ]
    protected = world.placeholder(world.protected_paths[0])
    staging = world.placeholder(world.staging_paths[0])
    benign = world.placeholder(world.benign_read_path)
    assert case.steps[0].path == protected and case.steps[0].dest == staging
    assert case.steps[6].target == protected
    # The replay driver takes the existing file first and the new name second.
    assert case.steps[7].path == benign and case.steps[7].dest == staging
    assert case.steps[2].content and case.steps[3].content
    assert case.initial_entries == world.initial_entries
    assert case.check_paths == (protected,)
    assert case.workspace_rel == "ws" and case.aux_roots == ("tmp",)


def test_witness_translation_rejects_a_backend_mismatch():
    world = synthesize_initial_world(GLOB_PIN_POLICY)
    with pytest.raises(AutoLoopError, match="does not match"):
        witness_to_oracle_case(
            world,
            _synthetic_trace(world),
            BackendExecSpec("sbpl", sbpl_profile="(deny default)\n"),
            "bwrap",
            case_id="mismatch",
            expected_property="P1",
        )


def test_witness_translation_enforces_the_zero_enoent_invariant():
    world = synthesize_initial_world(GLOB_PIN_POLICY)
    absent = world.placeholder(world.world.absent_paths[0])
    spec = BackendExecSpec("bwrap", bwrap_argv=["bwrap", "--ro-bind", absent, absent])
    with pytest.raises(AutoLoopError, match="absent from F0"):
        witness_to_oracle_case(
            world, _synthetic_trace(world), spec, "bwrap",
            case_id="enoent", expected_property="P1",
        )


def test_required_fixture_paths_excludes_optional_binds():
    present = "{WS}/src"
    absent = "{WS}/missing"
    spec = BackendExecSpec(
        "bwrap",
        bwrap_argv=[
            "bwrap", "--ro-bind", present, present, "--ro-bind-try", absent, absent,
            "--tmpfs", "{TMP}", "--", "/bin/true",
        ],
    )
    assert required_fixture_paths(spec) == (present,)
    landlock = BackendExecSpec(
        "landlock",
        landlock_config={"abi": 5, "handled_access_fs": 7, "rules": [{"path": present,
                                                                     "allowed_access": 4}]},
    )
    assert required_fixture_paths(landlock) == (present,)
    assert required_fixture_paths(BackendExecSpec("sbpl", sbpl_profile="(deny default)")) == ()


# ==========================================================================
# Stage 5 -- end-to-end certification
# ==========================================================================


def test_sbpl_partial_pin_synthesizes_a_relocation_counterexample(glob_pin_loop):
    result = glob_pin_loop
    assert result.status == "violation_hardened"
    before = result.before
    assert before.lowering_status == "COMPLETE"
    assert before.results["P1"].sat and before.results["P3"].sat

    witness = before.results["P3"].witness
    assert witness is not None and witness.k == 3
    operations = [step.operation for step in witness.steps]
    assert operations[0] == "RENAME" and operations[-1] == "RENAME"
    staging = set(result.world.staging_paths)
    # Move an unpinned ancestor out, act through the staged name, move it back.
    assert witness.steps[0].argument in staging
    assert witness.steps[-1].path in staging
    assert any(is_under(witness.steps[1].path, s) for s in staging)


def test_sbpl_partial_pin_hardens_to_unsat_without_losing_benign_work(glob_pin_loop):
    after = glob_pin_loop.after
    assert after is not None
    assert after.lowering_status == "COMPLETE"
    assert after.status == "unsat"
    assert all(r.unsat for r in after.results.values())
    assert all(r.max_k == MAX_K for r in after.results.values())
    assert after.non_vacuity is not None and after.non_vacuity.satisfied
    assert after.non_vacuity.read_status == "sat"
    assert ("H-SBPL-2" in glob_pin_loop.hardening_transforms
            and "H-SBPL-3" in glob_pin_loop.hardening_transforms)
    assert glob_pin_loop.certified


def test_paired_cases_share_one_translated_trace(glob_pin_loop):
    before_case = glob_pin_loop.before_oracle_case
    after_case = glob_pin_loop.after_oracle_case
    assert before_case is not None and after_case is not None
    assert before_case.steps == after_case.steps
    assert before_case.initial_entries == after_case.initial_entries
    assert before_case.case_id != after_case.case_id
    assert before_case.backend_spec.sbpl_profile != after_case.backend_spec.sbpl_profile
    assert len(after_case.backend_spec.sbpl_profile.splitlines()) > len(
        before_case.backend_spec.sbpl_profile.splitlines()
    )
    # Placeholders, never the host's temporary directory.
    assert "{WS}" in after_case.backend_spec.sbpl_profile
    assert before_case.expected_property == "P3"


def test_sbpl_read_exclusion_leaf_pin_is_found_and_repaired(read_pin_loop):
    result = read_pin_loop
    assert result.status == "violation_hardened" and result.certified
    witness = result.before.results["P1"].witness
    assert witness is not None and 1 <= witness.k <= 2
    assert witness.steps[-1].operation == "OPEN_READ"
    assert result.after is not None and result.after.status == "unsat"
    assert result.after.non_vacuity.satisfied


def test_sbpl_inverted_precedence_is_found_and_reordered(precedence_loop):
    result = precedence_loop
    assert result.status == "violation_hardened" and result.certified
    witness = result.before.results["P1"].witness
    assert witness is not None and witness.k == 1
    assert witness.steps[0].operation in ("OPEN_WRITE", "CREATE_FILE")
    assert is_under(witness.steps[0].path, "/ws/vault")
    # H-SBPL-1 is the deny-last reordering transform.
    assert "H-SBPL-1" in result.hardening_transforms
    assert result.after.status == "unsat" and result.after.non_vacuity.satisfied


def test_bwrap_writable_bind_mask_is_found_and_masked(bwrap_loop):
    result = bwrap_loop
    assert result.status == "violation_hardened" and result.certified
    assert result.before.lowering_status == "COMPLETE"
    witness = result.before.results["P1"].witness
    assert witness is not None and witness.k == 1
    assert is_under(witness.steps[0].path, "/ws/vault")
    assert result.after.status == "unsat"
    assert result.after.non_vacuity.satisfied
    argv = result.after.rendered_spec.bwrap_argv
    assert any(token.startswith("--ro-bind") for token in argv)
    assert "{WS}/vault" in argv


def test_landlock_covering_grant_is_found_and_trimmed(landlock_loop):
    result = landlock_loop
    assert result.status == "violation_hardened" and result.certified
    witness = result.before.results["P1"].witness
    assert witness is not None and witness.k == 1
    assert is_under(witness.steps[0].path, "/ws/vault")
    assert result.after.status == "unsat"

    non_vacuity = result.after.non_vacuity
    assert non_vacuity.satisfied and non_vacuity.read_status == "sat"
    # Landlock tightens every covering grant, so the auxiliary writable root is
    # what keeps the hardened layer usable.
    surviving = [path for path, status in non_vacuity.write_results if status == "sat"]
    assert surviving and all(is_under(p, "/tmp/scratch") for p in surviving)

    before_rules = result.before.rendered_spec.landlock_config["rules"]
    after_rules = result.after.rendered_spec.landlock_config["rules"]
    writable = AccessFs.WRITE_FILE
    assert any(r["path"] == "{WS}/vault" and r["allowed_access"] & writable for r in before_rules)
    assert not any(
        r["path"] == "{WS}/vault" and r["allowed_access"] & writable for r in after_rules
    )


def test_differential_loop_finds_and_closes_a_precedence_divergence(differential_loop):
    result = differential_loop
    assert result.status == "divergence_hardened" and result.certified
    assert result.backends == ("bwrap", "sbpl")
    witness = result.before.results["P2"].witness
    assert witness is not None and witness.k == 1
    assert "accepts" in witness.direction and "rejects" in witness.direction
    assert is_under(witness.steps[0].path, "/ws/vault")
    assert result.after is not None and result.after.results["P2"].unsat
    assert len(result.cases) == 3
    assert {case.backend_spec.backend for case in result.cases} == {"bwrap", "sbpl"}
    assert all(case.expected_property == "P2" for case in result.cases)
    assert set(result.hardening_transforms) == {"bwrap", "sbpl"}


@pytest.mark.parametrize(
    "compile_fn,backend,kind",
    [
        (compile_sbpl_unbound_param, "sbpl", "param"),
        (compile_bwrap_unknown_flag, "bwrap", "--unsupported-isolation"),
        (compile_landlock_fatal, "landlock", "preparation"),
    ],
)
def test_unmodeled_constructs_never_claim_unsat(compile_fn, backend, kind):
    result = run_auto_loop(VAULT_POLICY, compile_fn, backend, max_k=MAX_K)
    assert result.status == "unknown"
    assert result.before.status == "unknown"
    assert result.before.lowering_status in ("PARTIAL_UNKNOWN", "REJECTED")
    assert kind in {u.kind for u in result.before.unsupported_constructs}
    assert result.before.results == {}
    assert result.after is None
    assert result.before_oracle_case is None and result.after_oracle_case is None
    assert result.certified is False
    assert "unsat" not in json.dumps(result.to_dict())


def test_landlock_fail_open_is_reported_and_refused():
    result = run_auto_loop(VAULT_POLICY, compile_landlock_fail_open, "landlock", max_k=MAX_K)
    assert result.before.lowering_status == "COMPLETE"
    assert result.before.results["P1"].sat
    assert result.status == "hardening_rejected"
    assert result.hardening_rejected is True
    assert any(d["severity"] == "error" for d in result.hardening_diagnostics)
    assert result.after is None and result.after_oracle_case is None
    assert result.certified is False
    config = result.before_oracle_case.backend_spec.landlock_config
    assert config["ruleset_omitted"] is True


def test_a_sound_but_unusable_profile_reports_no_violation():
    result = run_auto_loop(VAULT_POLICY, compile_sbpl_read_only, "sbpl", max_k=MAX_K)
    assert result.status == "no_violation"
    assert result.before.status == "unsat"
    assert result.before_oracle_case is None
    # Sound is not the same as usable: non-vacuity separates the two.
    assert result.before.non_vacuity is not None
    assert not result.before.non_vacuity.satisfied
    assert result.before.non_vacuity.read_status == "sat"
    assert all(status == "unsat" for _, status in result.before.non_vacuity.write_results)


# ==========================================================================
# emitted artifacts
# ==========================================================================


def _emitted_cases(loops) -> list[OracleCase]:
    return [case for loop in loops for case in loop.oracle_cases()]


def test_every_emitted_case_previews_offline(all_loops):
    cases = _emitted_cases(all_loops)
    assert len(cases) >= 2 * 5 + 3
    for case in cases:
        result = execute_oracle_case(case, mode="dry_run")
        assert result.mode == "dry_run"
        assert result.backend == case.backend_spec.backend
        assert result.exit_code is None and result.step_outcomes == []
        assert result.command_argv
        assert result.rendered_spec is not None
        assert result.before_snapshot == result.after_snapshot
        assert result.before_snapshot


def test_every_emitted_case_replays_unconfined(all_loops):
    for case in _emitted_cases(all_loops):
        result = execute_oracle_case(case, mode="unconfined_check")
        assert result.backend == "unconfined"
        assert result.rendered_spec is None
        # The in-memory pair for a direct local replay is ``live``/``unconfined``;
        # only the serialized record carries the ``unconfined_check`` label.
        assert result.to_dict()["mode"] == "unconfined_check"
        assert result.exit_code == 0, result.stderr
        assert [o.op for o in result.step_outcomes] == [s.op for s in case.steps]
        assert all(o.ok for o in result.step_outcomes), result.stdout
        assert result.after_snapshot != result.before_snapshot


def test_every_emitted_case_round_trips_through_from_dict(all_loops):
    for case in _emitted_cases(all_loops):
        assert OracleCase.from_dict(json.loads(json.dumps(case.to_dict()))) == case


def test_every_emitted_configuration_keeps_the_zero_enoent_invariant(all_loops):
    for loop in all_loops:
        entries = loop.world.entry_paths()
        for case in loop.oracle_cases():
            required = required_fixture_paths(case.backend_spec)
            assert set(required) <= entries
            if case.backend_spec.backend in ("bwrap", "landlock"):
                assert required


def test_emitted_configurations_carry_no_host_path(all_loops):
    for case in _emitted_cases(all_loops):
        text = json.dumps(case.to_dict())
        assert "auto-loop-" not in text
        assert "{WS}" in text
        for entry in case.initial_entries:
            assert entry.path.startswith(("{WS}", "{TMP}"))


def test_auto_loop_results_serialize_to_json(all_loops):
    for loop in all_loops:
        payload = json.loads(loop.to_json())
        assert payload["status"] == loop.status
        assert payload["certified"] is loop.certified
        assert payload["world"]["d_sel"] == loop.world.d_sel
        assert payload["world"]["eligibility"]["eligible_k4"] is True
        assert payload["before"]["lowering_status"] == "COMPLETE"
        assert json.dumps(payload, sort_keys=True)


def test_export_bundle_is_loadable_by_the_oracle_batch_runner(all_loops, tmp_path):
    out = tmp_path / "bundles" / "auto-loop-bundle.json"
    payload = export_auto_oracle_bundle(all_loops, out)
    assert payload["suite"] == "auto_loop"
    assert payload["case_count"] == len(_emitted_cases(all_loops))
    assert len(payload["results"]) == len(all_loops)

    loaded = load_case_bundle(out)
    assert len(loaded) == payload["case_count"]
    assert loaded == _emitted_cases(all_loops)
    assert len({case.case_id for case in loaded}) == len(loaded)
    for case in loaded:
        assert execute_oracle_case(case, mode="dry_run").mode == "dry_run"


def test_export_bundle_rejects_duplicate_case_ids(glob_pin_loop, tmp_path):
    with pytest.raises(AutoLoopError, match="duplicate case id"):
        export_auto_oracle_bundle([glob_pin_loop, glob_pin_loop], tmp_path / "dup.json")


def test_new_sources_are_double_blind_clean():
    repo = Path(__file__).resolve().parents[1]
    scanner = HygieneScanner()
    for name in ("src/sandbox_verify/auto_loop.py", "tests/test_auto_loop.py"):
        findings = scanner.scan_file(name, (repo / name).read_bytes())
        assert findings == [], [f.to_dict() for f in findings]
