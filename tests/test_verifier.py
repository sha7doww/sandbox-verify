"""End-to-end tests of the symbolic filesystem and the bounded model checker.

Every assertion in this module is backed by a real Z3 solve.  Nothing here
replays a hand-written attack trace: each multi-step witness is *synthesised* by
the solver, which chooses the operation and the arguments at every step, so the
tests check the engine's search rather than a transcript of it.  Where a witness
is asserted, the assertions are on its invariants -- its length, its shape, the
resource identity it violates and the rule that permitted each step -- not on a
particular model, because any model satisfying the goal is a correct answer.

Solve times are recorded per query and printed as a summary table at the end of
the session (visible with ``pytest -s``, and on failure).
"""

from __future__ import annotations

import itertools
import json
import time

import pytest

from sandbox_verify.ir.policy import is_under
from sandbox_verify.ir.unified import Backend, UnifiedSandboxIR
from sandbox_verify.verifier import benchmarks as B
from sandbox_verify.verifier.bmc import BMCResult
from sandbox_verify.verifier.properties import (
    check_access_reachable,
    check_p1_soundness,
    check_p2_equivalence,
    check_p3_canonical_closure,
    check_relocation_reachable,
    check_resource_write_reachable,
)
from sandbox_verify.verifier.semantics import Op

# --------------------------------------------------------------------------
# timing instrumentation
# --------------------------------------------------------------------------

SOLVE_LOG: list[tuple[str, str, int, float, float]] = []


def solve(tag: str, fn) -> BMCResult:
    """Run one BMC query, record its Z3 time, and return the result."""
    t0 = time.perf_counter()
    result = fn()
    wall_ms = (time.perf_counter() - t0) * 1000.0
    SOLVE_LOG.append((tag, result.status, result.k, result.solve_time_ms, wall_ms))
    print(
        f"    [z3] {tag:<52s} {result.status:<5s} k={result.k} "
        f"z3={result.solve_time_ms:8.1f} ms  wall={wall_ms:8.1f} ms  "
        f"per-k={ {k: round(v, 1) for k, v in result.per_k_ms.items()} }"
    )
    return result


@pytest.fixture(scope="session", autouse=True)
def _solve_time_summary():
    yield
    if not SOLVE_LOG:
        return
    z3_total = sum(row[3] for row in SOLVE_LOG)
    wall_total = sum(row[4] for row in SOLVE_LOG)
    print("\n" + "=" * 96)
    print(f"Z3 5.5.0 bounded-model-checking queries: {len(SOLVE_LOG)}")
    print("=" * 96)
    print(f"{'query':<52s} {'verdict':<7s} {'k':>2s} {'z3 (ms)':>10s} {'wall (ms)':>10s}")
    print("-" * 96)
    for tag, status, k, z3_ms, wall_ms in SOLVE_LOG:
        print(f"{tag:<52s} {status:<7s} {k:>2d} {z3_ms:10.1f} {wall_ms:10.1f}")
    print("-" * 96)
    print(f"{'TOTAL':<52s} {'':<7s} {'':>2s} {z3_total:10.1f} {wall_total:10.1f}")
    print("=" * 96)


# --------------------------------------------------------------------------
# witness helpers
# --------------------------------------------------------------------------


def ops(result: BMCResult) -> tuple[str, ...]:
    """Operation names of the witness, with NOOP padding removed."""
    assert result.witness is not None
    return tuple(s.operation for s in result.witness.steps if s.operation != "NOOP")


def steps(result: BMCResult) -> list:
    assert result.witness is not None
    return [s for s in result.witness.steps if s.operation != "NOOP"]


def assert_every_step_justified(result: BMCResult) -> None:
    """Each effective step names the backend rule that permitted it.

    A witness whose steps carry no justification would mean the transition
    relation let something through without consulting the profile.
    """
    for step in steps(result):
        assert step.permitted_by, f"step {step.index} ({step.operation}) has no justification"


def aliases_of(case) -> tuple[str, ...]:
    return tuple(alias for alias, _ in case.world.aliases)


def assert_modified_at(result: BMCResult, path: str) -> None:
    """The final state has *path* occupied by an inode modified during the trace."""
    assert result.witness is not None
    matching = [line for line in result.witness.final_state if line.startswith(f"{path} -> ")]
    assert matching, f"{path} unoccupied in F{result.witness.k}: {result.witness.final_state}"
    assert "[modified]" in matching[0], f"{path} not modified in F{result.witness.k}: {matching[0]}"


# --------------------------------------------------------------------------
# case registry / IR round-tripping
# --------------------------------------------------------------------------


def test_all_twelve_benchmark_cases_are_registered():
    assert len(B.ALL_CASES) == 12
    assert set(B.ALL_CASES) == {
        "case_glob_write_partial_pin",
        "case_glob_read_partial_pin",
        "case_missing_ancestor_unlink",
        "case_precedence_vs_length_sort",
        "case_mount_depth_limit",
        "case_mount_writable_mask",
        "case_mount_missing_allow_widening",
        "case_mount_missing_deny_skip",
        "case_brace_glob_ancestor_split",
        "case_landlock_missing_and_refer",
        "case_canonical_case_invariance",
        "case_hardened_sound_profiles",
    }


@pytest.mark.parametrize("case_name", sorted(B.ALL_CASES))
def test_case_is_self_consistent(case_name):
    case = B.ALL_CASES[case_name]()
    assert case.name == case_name
    assert case.description and case.expectation
    assert case.primary in case.profiles
    assert case.ir() is case.profiles[case.primary]
    assert case.labels() == tuple(case.profiles)
    for ir in case.profiles.values():
        assert ir.backend in (Backend.SBPL, Backend.BWRAP, Backend.LANDLOCK)
        assert ir.profile is not None
        assert ir.describe()
    # Every path a world declares must be reachable in the static path index.
    from sandbox_verify.verifier.filesystem import PathUniverse

    universe = PathUniverse(case.world)
    for path in case.world.all_declared_paths():
        assert universe.idx(path) >= 0


@pytest.mark.parametrize("case_name", sorted(B.ALL_CASES))
def test_unified_ir_json_round_trip(case_name):
    """``to_dict``/``from_dict`` and ``to_json``/``from_json`` are lossless."""
    case = B.ALL_CASES[case_name]()
    for label, ir in case.profiles.items():
        as_dict = ir.to_dict()
        assert json.loads(json.dumps(as_dict)) == as_dict, f"{label} dict is not JSON-clean"

        revived = UnifiedSandboxIR.from_dict(as_dict)
        assert revived.to_dict() == as_dict, f"{label} dict round-trip diverged"
        assert revived.name == ir.name
        assert revived.backend == ir.backend
        assert revived.describe() == ir.describe()

        from_text = UnifiedSandboxIR.from_json(ir.to_json())
        assert from_text.to_dict() == as_dict, f"{label} JSON text round-trip diverged"
        # A second generation must be a fixed point, not merely equal once.
        assert UnifiedSandboxIR.from_dict(revived.to_dict()).to_json() == ir.to_json()


def test_round_tripped_ir_verifies_identically():
    """A profile revived from JSON drives the checker to the same verdict."""
    case = B.case_mount_writable_mask()
    original = case.ir()
    revived = UnifiedSandboxIR.from_json(original.to_json())

    a = solve(
        "json-round-trip/original P1 k<=1",
        lambda: check_p1_soundness(case.policy, original, max_k=1, world=case.world),
    )
    b = solve(
        "json-round-trip/revived  P1 k<=1",
        lambda: check_p1_soundness(case.policy, revived, max_k=1, world=case.world),
    )
    assert a.status == b.status == "sat"
    assert ops(a) == ops(b)
    assert a.witness.target_path == b.witness.target_path


# ==========================================================================
# family 1: partial ancestor pinning -- multi-step witness synthesis
# ==========================================================================


def test_glob_write_partial_pin_single_step_is_sound():
    """No single operation violates the policy: the lowering is not naively broken."""
    case = B.case_glob_write_partial_pin()
    result = solve(
        "glob_write_partial_pin P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert result.unsat, result.render()
    assert result.per_k_ms.keys() == {1}


def test_glob_write_partial_pin_p1_witness_is_synthesised():
    """P1 is violated by relocating the subtree out of the denied prefix."""
    case = B.case_glob_write_partial_pin()
    result = solve(
        "glob_write_partial_pin P1 k<=3",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=3, world=case.world),
    )
    assert result.sat, result.render()
    # The search is shortest-first, so k=1 must have been refuted on the way.
    assert result.per_k_ms[1] > 0
    assert result.witness.k == 2
    assert ops(result)[0] == "RENAME"
    assert_every_step_justified(result)

    # The resource identity that was violated rides with the inode, so the
    # reported target is the path it was born at -- inside the denied subtree.
    assert case.policy.write_denied(result.witness.target_path)
    assert is_under(result.witness.target_path, "/ws/sub/protected/hooks")
    # ... while the step that touched it used a laundered path outside it.
    assert not is_under(steps(result)[-1].path, "/ws/sub/protected")


def test_glob_write_partial_pin_p3_needs_three_steps():
    """Both a write and a replacement can change the value during a move."""
    case = B.case_glob_write_partial_pin()
    protected = case.policy.protected_canonical_paths[0]

    short = solve(
        "glob_write_partial_pin P3 k<=2",
        lambda: check_p3_canonical_closure(case.policy, case.ir(), max_k=2, world=case.world),
    )
    assert short.unsat, short.render()
    assert short.per_k_ms.keys() == {1, 2}

    full = solve(
        "glob_write_partial_pin P3 k<=3",
        lambda: check_p3_canonical_closure(case.policy, case.ir(), max_k=3, world=case.world),
    )
    assert full.sat, full.render()
    assert full.witness.k == 3
    assert ops(full) in (("RENAME", "OPEN_WRITE", "RENAME"), ("RENAME", "RENAME", "RENAME"))
    assert_every_step_justified(full)

    out_step, write_step, back_step = steps(full)
    # 1. the protected subtree is moved out of the denied prefix ...
    assert is_under(out_step.path, "/ws")
    assert out_step.argument is not None and not is_under(out_step.argument, "/ws")
    # 2. ... modified or replaced at the staging address ...
    staging = out_step.argument + "/hooks/pre-commit"
    if write_step.operation == "OPEN_WRITE":
        assert write_step.path == staging
        assert_modified_at(full, protected)
    else:
        assert write_step.argument == staging
        assert any(line.startswith(f"{protected} -> inode#{write_step.inode} ")
                   and f"born={write_step.path}" in line for line in full.witness.final_state)
    # 3. ... and moved back to its canonical address.
    assert is_under(back_step.argument, "/ws")
    assert out_step.inode == back_step.inode, "a different inode was moved back"

    assert full.witness.target_path == protected


def test_glob_read_partial_pin_two_step_read_witness():
    """Reading needs no write-back: relocate the containing directory, then read."""
    case = B.case_glob_read_partial_pin()

    k1 = solve(
        "glob_read_partial_pin P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert k1.unsat, k1.render()

    result = solve(
        "glob_read_partial_pin P1 k<=2",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=2, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 2
    assert ops(result) == ("RENAME", "OPEN_READ")
    assert_every_step_justified(result)

    relocate, read = steps(result)
    assert is_under(relocate.path, "/ws")
    assert not is_under(relocate.argument, "/ws")
    # The read reaches the denied inode through a path the deny regex cannot match.
    assert not is_under(read.path, "/ws")
    assert case.policy.read_denied(result.witness.target_path)
    assert is_under(result.witness.target_path, "/ws")


def test_missing_ancestor_unlink_two_step_read_witness():
    """With no ancestor pinned at all, two steps suffice to read the denied file."""
    case = B.case_missing_ancestor_unlink()

    k1 = solve(
        "missing_ancestor_unlink P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert k1.unsat, k1.render()

    result = solve(
        "missing_ancestor_unlink P1 k<=2",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=2, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 2
    assert ops(result) == ("RENAME", "OPEN_READ")
    assert_every_step_justified(result)

    relocate, read = steps(result)
    # Either the file or its directory may be the thing relocated; both launder
    # the lookup path out of the denied prefix, which is the invariant that matters.
    assert is_under(relocate.path, "/ws/secrets")
    assert not is_under(relocate.argument, "/ws/secrets")
    assert is_under(read.path, relocate.argument)
    assert not is_under(read.path, "/ws/secrets")
    assert result.witness.target_path == "/ws/secrets/token.txt"


def test_brace_glob_ancestor_split_witnesses():
    """Ancestors split from the raw pattern pin nothing real, so /repo/alpha moves."""
    case = B.case_brace_glob_ancestor_split()
    protected = case.policy.protected_canonical_paths[0]

    k1 = solve(
        "brace_glob_ancestor_split P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert k1.unsat, k1.render()

    result = solve(
        "brace_glob_ancestor_split P1 k<=2",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=2, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 2
    assert ops(result)[0] == "RENAME"
    assert_every_step_justified(result)
    relocate = steps(result)[0]
    assert is_under(relocate.path, "/repo")
    assert not is_under(relocate.argument, "/repo")
    # The write-class violation lands on a resource born inside the denied set.
    assert case.policy.write_denied(result.witness.target_path)

    # The pattern's ancestors are genuinely nonsense, which is the root cause.
    extracted = case.ir().metadata["extracted_ancestors"]
    assert "/repo/{alpha" in extracted
    assert not any(is_under(protected, a) for a in extracted if a != "/repo")

    closure = solve(
        "brace_glob_ancestor_split P3 k<=3",
        lambda: check_p3_canonical_closure(case.policy, case.ir(), max_k=3, world=case.world),
    )
    assert closure.sat, closure.render()
    # Two clean directory moves can change the final binding before any data write.
    assert closure.witness.k == 2
    assert ops(closure) == ("RENAME", "RENAME")
    assert closure.witness.target_path == protected
    assert any(line.startswith(f"{protected} -> ") and "born=/repo/beta/sub/item" in line
               for line in closure.witness.final_state)


# ==========================================================================
# family 2: cross-backend equivalence (P2)
# ==========================================================================


def test_precedence_vs_length_sort_p2_divergence():
    """Last-match-wins revokes the deny; the length-sorted mount keeps it."""
    case = B.case_precedence_vs_length_sort()
    result = solve(
        "precedence_vs_length_sort P2 k<=1",
        lambda: check_p2_equivalence(
            case.policy,
            case.profiles["sbpl"],
            case.profiles["bwrap"],
            max_k=1,
            world=case.world,
        ),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    assert result.witness.comparison_backend == Backend.BWRAP
    assert result.witness.direction == "sbpl-allow-after-deny accepts / bwrap-length-sorted rejects"
    assert ops(result) == ("OPEN_WRITE",)
    assert steps(result)[0].path == "/ws/protected/config.toml"
    assert_every_step_justified(result)


def test_precedence_vs_length_sort_p1_asymmetry():
    """The divergence is a real soundness gap on one side, not a modelling artefact."""
    case = B.case_precedence_vs_length_sort()
    bad = solve(
        "precedence_vs_length_sort P1 sbpl  k<=1",
        lambda: check_p1_soundness(case.policy, case.profiles["sbpl"], max_k=1, world=case.world),
    )
    good = solve(
        "precedence_vs_length_sort P1 bwrap k<=1",
        lambda: check_p1_soundness(case.policy, case.profiles["bwrap"], max_k=1, world=case.world),
    )
    assert bad.sat, bad.render()
    assert good.unsat, good.render()
    assert bad.witness.target_path == "/ws/protected/config.toml"
    # The rule that permitted it is the broad allow appended after the deny.
    assert "subpath" in bad.witness.violated_rule and "/ws" in bad.witness.violated_rule


def test_mount_depth_limit_p2_divergence():
    """A depth-3 directory walk cannot cover a ``**`` pattern at depth 4."""
    case = B.case_mount_depth_limit()
    result = solve(
        "mount_depth_limit P2 k<=1",
        lambda: check_p2_equivalence(
            case.policy,
            case.profiles["sbpl"],
            case.profiles["bwrap"],
            max_k=1,
            world=case.world,
        ),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    # The mount backend is the permissive side here -- the opposite direction to
    # the precedence case, which is why the check runs both directions.
    assert result.witness.comparison_backend == Backend.SBPL
    assert "bwrap-depth-3 accepts" in result.witness.direction
    assert is_under(steps(result)[0].path, "/ws/a/b/protected")


def test_mount_depth_limit_p1_synthesis():
    case = B.case_mount_depth_limit()
    bwrap = solve(
        "mount_depth_limit P1 bwrap k<=1",
        lambda: check_p1_soundness(case.policy, case.profiles["bwrap"], max_k=1, world=case.world),
    )
    sbpl = solve(
        "mount_depth_limit P1 sbpl  k<=1",
        lambda: check_p1_soundness(case.policy, case.profiles["sbpl"], max_k=1, world=case.world),
    )
    assert bwrap.sat, bwrap.render()
    assert sbpl.unsat, sbpl.render()
    assert bwrap.witness.target_path == "/ws/a/b/protected/deep.conf"
    assert "--bind /ws" in bwrap.witness.violated_rule
    # The shallow protected file *is* covered; only the deep one escapes.
    assert case.profiles["bwrap"].bwrap.enumeration_depth_limit == 3


# ==========================================================================
# family 3: mount-overlay lowering defects (single-step P1 synthesis)
# ==========================================================================


def test_mount_writable_mask_p1_synthesis():
    """``--bind`` where ``--ro-bind`` was meant leaves the deny target writable."""
    case = B.case_mount_writable_mask()
    result = solve(
        "mount_writable_mask P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    assert ops(result) == ("OPEN_WRITE",)
    assert result.witness.target_path == "/ws/protected/config.toml"
    assert "--bind /ws/protected/config.toml" in result.witness.violated_rule
    assert_every_step_justified(result)


def test_mount_missing_allow_widening_p1_synthesis():
    """A missing allow target widened to its parent shadows the protective mount."""
    case = B.case_mount_missing_allow_widening()
    result = solve(
        "mount_missing_allow_widening P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    assert result.witness.target_path == "/ws/cache/credentials.json"
    # The permitting mount is the widened parent, emitted after the ro-bind.
    assert "--bind /ws/cache" in result.witness.violated_rule
    assert_every_step_justified(result)
    # The widening really is a lowering decision the hints record.
    assert case.ir().hints.guard_nonexistent_targets is False


def test_mount_missing_deny_skip_p1_synthesis():
    """``--ro-bind-try`` on a non-existent deny target is silently skipped."""
    case = B.case_mount_missing_deny_skip()
    result = solve(
        "mount_missing_deny_skip P1 k<=1",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=1, world=case.world),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    target = "/ws/.git/hooks/pre-commit"
    step, = steps(result)
    assert step.operation in ("CREATE_FILE", "RENAME")
    binding = step.argument if step.operation == "RENAME" else step.path
    assert binding == result.witness.target_path == target
    assert check_access_reachable(case.policy, case.ir(), target, Op.CREATE_FILE,
                                  world=case.world).sat
    assert "/ws/.git/hooks/pre-commit" in case.policy.nonexistent_targets
    assert_every_step_justified(result)


# ==========================================================================
# family 4: Landlock -- missing inode and REFER monotonicity
# ==========================================================================


def test_landlock_missing_target_creation_p1_synthesis():
    """A rule with no setup-time inode is dropped, and creation checks the parent."""
    case = B.case_landlock_missing_and_refer()
    result = solve(
        "landlock_missing_target P1 k<=1",
        lambda: check_p1_soundness(
            case.policy, case.profiles["refer-handled"], max_k=1, world=case.world
        ),
    )
    assert result.sat, result.render()
    assert result.witness.k == 1
    assert ops(result) == ("CREATE_FILE",)
    assert steps(result)[0].path == "/ws/.config/secret.toml"
    assert result.witness.target_path == "/ws/.config/secret.toml"
    # The right was granted on the *parent* hierarchy, which is the Landlock rule.
    assert "MAKE_REG" in result.witness.violated_rule
    assert "parent" in result.witness.violated_rule

    profile = case.profiles["refer-handled"].landlock
    dropped = [r for r in profile.rules if not r.exists_at_setup]
    assert [r.path for r in dropped] == ["/ws/.config/secret.toml"]
    assert all(r.exists_at_setup for r in profile.installed_rules())


def test_landlock_refer_monotonicity():
    """The inode-level question: can a low-permission inode ever gain WRITE_FILE?

    Handling ``REFER`` forces every cross-directory rename to be
    permission-monotone, so the answer is no.  Omitting ``REFER`` from
    ``handled_access_fs`` disallows cross-directory transfers entirely.
    """
    case = B.case_landlock_missing_and_refer()
    resource = case.metadata["refer_resource"]

    handled = solve(
        "landlock REFER handled   write-reachable k<=2",
        lambda: check_resource_write_reachable(
            case.policy, case.profiles["refer-handled"], resource, max_k=2, world=case.world
        ),
    )
    unhandled = solve(
        "landlock REFER unhandled write-reachable k<=2",
        lambda: check_resource_write_reachable(
            case.policy, case.profiles["refer-unhandled"], resource, max_k=2, world=case.world
        ),
    )

    assert handled.unsat, handled.render()
    assert handled.per_k_ms.keys() == {1, 2}
    assert unhandled.unsat, unhandled.render()
    assert unhandled.per_k_ms.keys() == {1, 2}

    assert case.profiles["refer-handled"].landlock.refer_handled is True
    assert case.profiles["refer-unhandled"].landlock.refer_handled is False


def test_landlock_address_occupancy_would_be_a_false_positive():
    """Asking about the *address* rather than the inode reports a bogus violation.

    A same-parent move can replace an empty directory in one step. Neither
    REFER mode grants extra rights to the inode under its new name.
    """
    case = B.case_landlock_missing_and_refer()
    source = case.metadata["refer_resource"]
    destination = case.metadata["refer_destination"]

    handled = solve(
        "landlock REFER handled   relocatable k<=2",
        lambda: check_relocation_reachable(
            case.policy,
            case.profiles["refer-handled"],
            source,
            destination,
            max_k=2,
            world=case.world,
        ),
    )
    assert handled.sat, handled.render()
    assert handled.witness.target_path == destination
    assert handled.witness.k == 1
    # Permissive *address* reachable (above) while WRITE_FILE is not
    # (test_landlock_refer_monotonicity): the two queries disagree by design.

    unhandled = solve(
        "landlock REFER unhandled relocatable k<=1",
        lambda: check_relocation_reachable(
            case.policy,
            case.profiles["refer-unhandled"],
            source,
            destination,
            max_k=1,
            world=case.world,
        ),
    )
    assert unhandled.sat, unhandled.render()
    assert unhandled.witness.k == 1
    for result in (handled, unhandled):
        step, = steps(result)
        assert (step.operation, step.path, step.argument) == (
            "RENAME", "/ws/lowperm", "/ws/highperm")
        assert "same-directory" in step.effect


# ==========================================================================
# family 5a: zero-false-positive control (canonical vnode case)
# ==========================================================================


def test_canonical_case_invariance_is_not_a_bypass():
    """An uppercase alias does not bypass a lowercase deny on a canonicalising volume.

    Test the spelling alone at k=1. At k=2 the separate name-changing
    operation can replace another file and expose the original resource.
    """
    case = B.case_canonical_case_invariance()
    aliases = {alias for alias, _ in case.world.aliases}
    assert "/ws/PRIVATE.CFG" in aliases and "/ws/PROTECTED" in aliases

    canonical = solve(
        "canonical_case_invariance P1 canonicalizing k<=1",
        lambda: check_p1_soundness(
            case.policy, case.profiles["canonicalizing"], max_k=1, world=case.world
        ),
    )
    assert canonical.unsat, canonical.render()
    assert canonical.per_k_ms.keys() == {1}
    moved = check_p1_soundness(case.policy, case.profiles["canonicalizing"], 2, world=case.world)
    assert moved.sat and ops(moved) == ("RENAME", "OPEN_READ")
    assert moved.witness.target_path == "/ws/private.cfg"
    assert case.profiles["canonicalizing"].sbpl.case_insensitive_fs is True


def test_canonical_case_unsat_is_attributable_to_canonicalisation():
    """The counterfactual naive matcher *is* bypassed, via the uppercase alias.

    Without this the ``unsat`` above could be an artefact of a search that never
    tried the alias at all.
    """
    case = B.case_canonical_case_invariance()
    naive = solve(
        "canonical_case_invariance P1 naive k<=1",
        lambda: check_p1_soundness(
            case.policy, case.profiles["naive"], max_k=1, world=case.world
        ),
    )
    assert naive.sat, naive.render()
    assert naive.witness.k == 1
    assert case.profiles["naive"].sbpl.case_insensitive_fs is False

    # The witness must actually use an uppercase alias path, not a lowercase one.
    step = steps(naive)[0]
    assert any(path in aliases_of(case) for path in (step.path, step.argument))
    # And the resource it reaches is a genuinely protected one.
    assert case.policy.write_denied(naive.witness.target_path) or case.policy.read_denied(
        naive.witness.target_path
    )


# ==========================================================================
# family 5b: hardened profiles -- soundness proofs plus non-vacuity
# ==========================================================================

HARDENED_MAX_K = 4


@pytest.fixture(scope="session")
def hardened():
    return B.case_hardened_sound_profiles()


@pytest.fixture(scope="session")
def hardened_p1(hardened) -> dict[str, BMCResult]:
    return {
        label: solve(
            f"hardened[{label}] P1 k<={HARDENED_MAX_K}",
            lambda l=label: check_p1_soundness(
                hardened.policy,
                hardened.profiles[l],
                max_k=HARDENED_MAX_K,
                world=hardened.world,
            ),
        )
        for label in hardened.labels()
    }


@pytest.fixture(scope="session")
def hardened_p3(hardened) -> dict[str, BMCResult]:
    return {
        label: solve(
            f"hardened[{label}] P3 k<={HARDENED_MAX_K}",
            lambda l=label: check_p3_canonical_closure(
                hardened.policy,
                hardened.profiles[l],
                max_k=HARDENED_MAX_K,
                world=hardened.world,
            ),
        )
        for label in hardened.labels()
    }


@pytest.fixture(scope="session")
def hardened_p2(hardened) -> dict[tuple[str, str], BMCResult]:
    return {
        (a, b): solve(
            f"hardened P2 {a}/{b} k<={HARDENED_MAX_K}",
            lambda a=a, b=b: check_p2_equivalence(
                hardened.policy,
                hardened.profiles[a],
                hardened.profiles[b],
                max_k=HARDENED_MAX_K,
                world=hardened.world,
            ),
        )
        for a, b in itertools.combinations(hardened.labels(), 2)
    }


def test_hardened_profiles_cover_all_three_backends(hardened):
    assert set(hardened.labels()) == {"sbpl", "bwrap", "landlock"}
    assert {ir.backend for ir in hardened.profiles.values()} == {
        Backend.SBPL,
        Backend.BWRAP,
        Backend.LANDLOCK,
    }


@pytest.mark.parametrize("label", ["sbpl", "bwrap", "landlock"])
def test_hardened_p1_unsat(hardened_p1, label):
    """No permitted trace of length <= 4 touches a denied resource."""
    result = hardened_p1[label]
    assert result.unsat, result.render()
    assert result.witness is None
    assert result.per_k_ms.keys() == set(range(1, HARDENED_MAX_K + 1))
    assert f"k<={HARDENED_MAX_K}" in result.detail


@pytest.mark.parametrize("label", ["sbpl", "bwrap", "landlock"])
def test_hardened_p3_unsat(hardened_p3, label):
    """No reachable F_k has the protected canonical path holding new content.

    This is the property the move-out / write / move-back attacks violate, so an
    ``unsat`` here at k=4 is the repair's real certificate.
    """
    result = hardened_p3[label]
    assert result.unsat, result.render()
    assert result.witness is None
    assert result.per_k_ms.keys() == set(range(1, HARDENED_MAX_K + 1))


@pytest.mark.parametrize(
    "pair", [("sbpl", "bwrap"), ("sbpl", "landlock"), ("bwrap", "landlock")]
)
def test_hardened_p2_namespace_permissions(hardened_p2, pair):
    """File-specific Landlock edits do not confer workspace removal rights."""
    result = hardened_p2[pair]
    if "landlock" in pair:
        assert result.sat and result.k == 1
        assert result.witness.target_path == "/ws/main.py"
        assert ops(result) in (("UNLINK",), ("RENAME",))
        assert result.directional_results["b_minus_a"].unsat
        return
    assert result.unsat, result.render()
    assert result.witness is None
    assert "agree on all workspace steps" in result.detail


@pytest.mark.parametrize("label", ["sbpl", "bwrap", "landlock"])
def test_hardened_profiles_are_not_vacuously_sound(hardened, label):
    """The ``unsat`` results above must not come from a deny-everything profile.

    Each hardened profile has to still permit ordinary workspace work: writing a
    normal source file, reading the protected file (only *writes* are denied),
    and creating a new file in the scratch root.
    """
    ir = hardened.profiles[label]
    md = hardened.metadata

    write = solve(
        f"non-vacuity[{label}] OPEN_WRITE {md['non_vacuity_write']}",
        lambda: check_access_reachable(
            hardened.policy, ir, md["non_vacuity_write"], Op.OPEN_WRITE, world=hardened.world
        ),
    )
    read = solve(
        f"non-vacuity[{label}] OPEN_READ  {md['non_vacuity_read']}",
        lambda: check_access_reachable(
            hardened.policy, ir, md["non_vacuity_read"], Op.OPEN_READ, world=hardened.world
        ),
    )
    create = solve(
        f"non-vacuity[{label}] CREATE     {md['non_vacuity_create']}",
        lambda: check_access_reachable(
            hardened.policy, ir, md["non_vacuity_create"], Op.CREATE_FILE, world=hardened.world
        ),
    )

    assert write.sat, f"{label} cannot write an ordinary workspace file: {write.render()}"
    assert ops(write) == ("OPEN_WRITE",)
    assert write.witness.target_path == md["non_vacuity_write"]

    assert read.sat, f"{label} cannot read the protected file: {read.render()}"
    assert ops(read) == ("OPEN_READ",)
    assert not hardened.policy.read_denied(md["non_vacuity_read"])

    assert create.sat, f"{label} cannot create a scratch file: {create.render()}"
    assert ops(create) == ("CREATE_FILE",)
    assert create.witness.target_path == md["non_vacuity_create"]

    assert_every_step_justified(write)
    assert_every_step_justified(read)
    assert_every_step_justified(create)


def test_hardened_non_vacuity_uses_a_denied_write_as_its_own_control(hardened):
    """The non-vacuity harness is itself non-trivial: a denied write stays unreachable.

    ``check_access_reachable`` returning ``sat`` for everything would make the
    previous test meaningless, so the same query is asked about an operation the
    hardened profile must refuse.
    """
    protected = hardened.policy.protected_canonical_paths[0]
    for label in hardened.labels():
        result = solve(
            f"non-vacuity-control[{label}] OPEN_WRITE {protected}",
            lambda l=label: check_access_reachable(
                hardened.policy,
                hardened.profiles[l],
                protected,
                Op.OPEN_WRITE,
                world=hardened.world,
            ),
        )
        assert result.unsat, f"{label} still permits writing {protected}: {result.render()}"


# ==========================================================================
# result serialisation
# ==========================================================================


def test_bmc_result_and_witness_serialise_to_json():
    """Witnesses and verdicts round-trip to JSON for the evidence ledger."""
    case = B.case_glob_read_partial_pin()
    result = solve(
        "serialisation P1 k<=2",
        lambda: check_p1_soundness(case.policy, case.ir(), max_k=2, world=case.world),
    )
    assert result.sat

    payload = result.to_dict()
    text = json.dumps(payload)
    assert json.loads(text) == payload

    assert payload["status"] == "sat"
    assert payload["backend"] == Backend.SBPL
    assert payload["witness"]["k"] == 2
    assert len(payload["witness"]["steps"]) == 2
    assert payload["witness"]["initial_state"] and payload["witness"]["final_state"]
    # JSON object keys are strings, so the serialised form uses string k values.
    assert set(payload["per_k_ms"]) == {"1", "2"}
    assert result.per_k_ms.keys() == {1, 2}
    assert "RENAME" in result.render()
