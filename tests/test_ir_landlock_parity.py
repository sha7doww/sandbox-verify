"""Compare raw setup rules on one synthetic tree, without compiler lowering."""

import json
from dataclasses import replace

import pytest
import z3

from sandbox_verify import extractors as ast, ir, smt_verify as smt, verifier as bmc
from sandbox_verify.ir.landlock import LandlockAccess as A, LandlockProfile, LandlockRule
from sandbox_verify.smt_verify.landlock_z3 import LandlockPolicy
from sandbox_verify.smt_verify.model import Op, Request

ROOT, SRC, DST = "/w", "/w/in", "/w/out"
ITEM, LATER, OTHER = "/w/in/item", "/w/in/later", "/w/out/item"
NODES = ((ROOT, "dir"), (SRC, "dir"), (DST, "dir"), (ITEM, "file"))
WORLD = bmc.WorldSpec("layer", tuple(bmc.NodeSpec(*n) for n in NODES), (LATER, OTHER))
SPEC = smt.SymbolicFsSpec(ROOT, nodes=(*NODES, (LATER, "absent"), (OTHER, "absent")))
RW = A.READ_FILE | A.WRITE_FILE
MOVE = A.MAKE_REG | A.REMOVE_FILE


def _models(profile):
    """Keep duplicates. The AST model learns absence independently from SPEC."""
    lowered = ir.UnifiedSandboxIR("layer", "landlock", landlock=profile)
    parsed = ast.ExtractedLandlockProfile(
        profile.abi_version, "best_effort", handled_access_fs=profile.handled_access_fs,
        handled_access_flags=ast.AccessFs(profile.handled_access_fs).flag_names(),
        rules=[
            ast.LandlockRule(
                r.path, r.path, r.access_mask, ast.AccessFs(r.access_mask).flag_names(),
                "read_write", "file" if r.path in (ITEM, LATER) else "directory", order=i,
            )
            for i, r in enumerate(profile.rules)
        ],
    )
    return lowered, parsed


@pytest.mark.parametrize("parent,child", [(ROOT, SRC), (SRC, ITEM), (SRC, SRC)])
@pytest.mark.parametrize("reverse", [False, True])
def test_additive_file_access(parent, child, reverse):
    rules = (LandlockRule(parent, A.WRITE_FILE), LandlockRule(child, A.READ_FILE))
    profile = LandlockProfile(rules=rules[::-1] if reverse else rules)
    assert profile.effective_mask(ITEM) == RW
    assert profile.permits(ITEM, RW)
    ok, reason = profile.explain(ITEM, RW)
    assert ok and f"{parent}, {child}" in reason
    assert not profile.permits(ITEM, RW | A.EXECUTE)

    lowered, parsed = _models(profile)
    # Only a direct write can hit this exclusion. SAT is the expected grant.
    policy = ir.PolicySpec(ROOT, write_deny=(ITEM,))
    spec = replace(SPEC, protected_write_paths=(ITEM,), benign_read_paths=(ITEM,),
                   benign_write_paths=(ITEM,))
    for op in (bmc.Op.OPEN_READ, bmc.Op.OPEN_WRITE):
        assert bmc.check_access_reachable(policy, lowered, ITEM, op, world=WORLD).sat
    assert smt.verify_landlock_non_vacuity(parsed, spec).status == "SAT"
    whole = bmc.check_p1_soundness(policy, lowered, 1, world=WORLD)
    local = smt.verify_landlock_p1(parsed, spec, 1)
    assert whole.status.upper() == local.status == "SAT"
    assert whole.witness.target_path == local.violated_target == ITEM


@pytest.mark.parametrize("inherited", [False, True])
def test_absent_rule_stays_dropped_after_creation(inherited):
    parent = A.MAKE_REG | (A.READ_FILE if inherited else 0)
    profile = LandlockProfile(rules=(
        LandlockRule(SRC, parent),
        LandlockRule(LATER, RW, exists_at_setup=False),
    ))
    assert profile.covering_rules(LATER) == profile.rules[:1]
    assert profile.effective_mask(LATER) == parent
    assert profile.permits(LATER, A.READ_FILE) is inherited
    assert not profile.permits(LATER, A.WRITE_FILE)
    lowered, parsed = _models(profile)
    policy = ir.PolicySpec(ROOT, read_deny=(LATER,))
    spec = replace(SPEC, protected_read_paths=(LATER,))
    assert bmc.check_access_reachable(policy, lowered, LATER, bmc.Op.CREATE_FILE, world=WORLD).sat
    for k in (1, 2):
        whole = bmc.check_p1_soundness(policy, lowered, k, world=WORLD)
        local = smt.verify_landlock_p1(parsed, spec, k)
        expected = "SAT" if inherited and k == 2 else "UNSAT"
        assert whole.status.upper() == local.status == expected


def _check_rename(profile, dest, expected):
    """Pin the same feasible move with creation and removal granted separately."""
    lowered, parsed = _models(profile)
    solver, fs, (step,), _ = bmc.BoundedModelChecker(
        WORLD, ir.PolicySpec(ROOT), lowered,
    ).build(1)
    solver.add(step.op == bmc.Op.RENAME, step.arg1 == fs.paths.idx(ITEM),
               step.arg2 == fs.paths.idx(dest))
    local = LandlockPolicy(parsed, SPEC)
    src = local.tree.id(ITEM)
    request = Request(Op.RENAME, src, local.tree.id(dest), 0, local.kinds[src], True)
    check = z3.Solver()
    check.add(request.feasible(local))
    assert check.check() == z3.sat
    check.add(local.permits(request))
    assert solver.check() == check.check() == (z3.sat if expected else z3.unsat)


@pytest.mark.parametrize("src,dst,allowed", [
    (RW, A.READ_FILE, True),             # strict subset
    (RW, RW, True),                      # equality
    (A.READ_FILE, RW, False),            # strict gain
    (A.READ_FILE, A.WRITE_FILE, False),  # smaller integer, incomparable sets
])
def test_refer_inherits_parent_and_compares_sets(src, dst, allowed):
    profile = LandlockProfile(rules=(
        LandlockRule(ROOT, MOVE | A.REFER),
        LandlockRule(SRC, src),
        LandlockRule(DST, dst),
    ))
    ok, reason = profile.refer_rename_allowed(SRC, DST)
    assert ok is allowed
    assert f"{ROOT}, {SRC}" in reason and f"{ROOT}, {DST}" in reason
    if not allowed:
        assert "WRITE_FILE" in reason
    _check_rename(profile, OTHER, allowed)


@pytest.mark.parametrize("side", [SRC, DST])
def test_refer_requires_both_parents(side):
    profile = LandlockProfile(rules=(LandlockRule(ROOT, MOVE), LandlockRule(side, A.REFER)))
    assert not profile.refer_rename_allowed(SRC, DST)[0]
    _check_rename(profile, OTHER, False)


@pytest.mark.parametrize("mode", ["exdev", "unrestricted"])
def test_unhandled_refer_mode(mode):
    profile = LandlockProfile(
        handled_access_fs=MOVE, unhandled_refer_mode=mode,
        rules=(LandlockRule(ROOT, MOVE | A.REFER),),
    )
    assert profile.permits(SRC, A.REFER) is (mode == "unrestricted")
    assert profile.refer_rename_allowed(SRC, DST)[0] is (mode == "unrestricted")
    assert profile.refer_rename_allowed(SRC, SRC)[0]
    # Both solvers model an enforced layer even when the IR opts into legacy behavior.
    _check_rename(profile, OTHER, False)
    _check_rename(profile, LATER, True)


def test_unhandled_bits_are_raw_but_cannot_count_as_gains():
    profile = LandlockProfile(
        handled_access_fs=MOVE | A.REFER | A.READ_FILE,
        rules=(LandlockRule(ROOT, MOVE | A.REFER | A.READ_FILE), LandlockRule(DST, A.WRITE_FILE)),
    )
    assert profile.effective_mask(DST) == MOVE | A.REFER | RW
    assert profile.permits(ITEM, RW)
    assert not profile.permits("/other", RW)
    assert profile.refer_rename_allowed(SRC, DST)[0]
    _check_rename(profile, OTHER, True)


def test_round_trip_preserves_order_coverage_and_nearest_ties():
    first = LandlockRule(SRC, A.READ_FILE, origin="first")
    second = LandlockRule(SRC, A.WRITE_FILE, origin="second")
    root = LandlockRule("/", A.EXECUTE)
    profile = LandlockProfile(
        rules=(first, LandlockRule("/w/i", A.READ_DIR), root, second,
               LandlockRule(ITEM, A.TRUNCATE, exists_at_setup=False)),
        name="ordered", notes="duplicate paths", unhandled_refer_mode="exdev",
    )
    restored = LandlockProfile.from_dict(json.loads(json.dumps(profile.to_dict())))
    assert restored == profile
    assert restored.covering_rules("//w/in/") == (root, first, second)
    assert restored.nearest_rule(ITEM) == first
    assert restored.effective_mask(ITEM) == RW | A.EXECUTE
    ok, reason = restored.explain(ITEM, RW | A.TRUNCATE)
    assert not ok and "TRUNCATE" in reason and f"/, {SRC}, {SRC}" in reason
    empty = LandlockProfile()
    assert empty.nearest_rule(ITEM) is None
    assert empty.covering_rules(ITEM) == ()
    assert empty.effective_mask(ITEM) == 0
    assert not empty.permits(ITEM, RW)
