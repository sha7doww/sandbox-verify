"""Offline contract checks for the two bounded models and the review artifact.

The examples are abstract filesystem declarations. No policy is installed and
no generated command or replay script is executed.
"""

from dataclasses import replace
import hashlib
import itertools
import json
from pathlib import Path, PurePosixPath
import re
import tarfile

import pytest
import z3

from sandbox_verify import extractors as ast, ir, smt_verify as smt, verifier as bmc
from sandbox_verify.artifact.exporter import DEFAULT_ALLOWLIST, HygieneScanner, export_artifact
from sandbox_verify.completeness.residuals import Glob, Literal, ResidualAutomaton, Subpath
from sandbox_verify.eval.parser_bench import ParserBenchmarkRow
from sandbox_verify.eval.tables import EvaluationReport, escape_latex, render_latex
from sandbox_verify.extractors import AccessFs as A
from sandbox_verify.harden import (
    harden_bwrap, harden_landlock, harden_sbpl, render_bwrap_argv, render_sbpl,
)
from sandbox_verify.oracle import InitialEntry, OracleCase, TraceStep, materialize_case
from sandbox_verify.smt_verify.landlock_z3 import LandlockPolicy
from sandbox_verify.smt_verify.model import Op as LocalOp, Request
from sandbox_verify.verifier import NodeSpec, Op, WorldSpec
from sandbox_verify.verifier.benchmarks import case_hardened_sound_profiles

ITEM = "/w/docs/item"
EDIT = "/w/edit"
NODES = (("/w", "dir"), ("/w/docs", "dir"), (ITEM, "file"), (EDIT, "file"))
WORLD = WorldSpec("shared", tuple(NodeSpec(*n) for n in NODES), free_file_slots=0)
SPEC = smt.SymbolicFsSpec(
    "/w", nodes=NODES, protected_write_paths=(ITEM,), canonical_integrity_paths=(ITEM,),
    benign_read_paths=(ITEM,), benign_write_paths=(EDIT,),
)
POLICY = ir.PolicySpec("/w", write_deny=(ITEM,), protected_canonical_paths=(ITEM,))


def _sbpl(*rules, canonical=()):
    profile = ir.SBPLProfile(rules, case_insensitive_fs=bool(canonical), canonical_nodes=canonical)
    return ir.UnifiedSandboxIR("rules", "sbpl", sbpl=profile)


def _bind(kind, path):
    return ir.BwrapMount(kind, path, source=path)


def _mounts(*entries):
    profile = ir.BwrapProfile(entries)
    return ir.UnifiedSandboxIR("mounts", "bwrap", bwrap=profile), ast.parse_bwrap_argv(
        profile.to_argv()
    )


def _layer(abi, grants, *, missing=(), handled=None):
    """Give both models the same prepared masks and explicit setup facts."""
    if handled is None:
        handled = A.from_all(abi)
    rules, records = [], []
    for i, (path, rights, kind) in enumerate(grants):
        rules.append(ir.LandlockRule(path, int(rights), exists_at_setup=path not in missing))
        records.append(ast.LandlockRule(path, path, int(rights), rights.flag_names(),
                                        "read_write", kind, order=i))
    profile = ir.LandlockProfile(abi, int(handled), tuple(rules), unhandled_refer_mode="exdev")
    parsed = ast.ExtractedLandlockProfile(
        abi, "best_effort", handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(), rules=records,
    )
    return ir.UnifiedSandboxIR("layer", "landlock", landlock=profile), parsed


def _compare(pair, writable, *, world=WORLD, spec=SPEC):
    """Use the same ordinary file for the positive read and separate writable control."""
    lowered, parsed = pair
    p1, p3, benign = {
        "sbpl": (smt.verify_sbpl_p1, smt.verify_sbpl_p3, smt.verify_sbpl_non_vacuity),
        "bwrap": (smt.verify_bwrap_p1, smt.verify_bwrap_p3, smt.verify_bwrap_non_vacuity),
        "landlock": (smt.verify_landlock_p1, smt.verify_landlock_p3,
                     smt.verify_landlock_non_vacuity),
    }[lowered.backend]
    for path, op in ((ITEM, Op.OPEN_READ), (EDIT, Op.OPEN_WRITE)):
        assert bmc.check_access_reachable(POLICY, lowered, path, op, world=world).sat
    control = benign(parsed, spec)
    assert control.status == "SAT"
    assert {(s.src_path, s.op) for s in control.witness_steps} == {
        (ITEM, "OPEN_READ"), (EDIT, "OPEN_WRITE"),
    }
    expected = "SAT" if writable else "UNSAT"
    for whole, local in ((bmc.check_p1_soundness, p1), (bmc.check_p3_canonical_closure, p3)):
        left = whole(POLICY, lowered, 1, world=world)
        right = local(parsed, spec, 1)
        assert left.status.upper() == right.status == expected
        if writable:
            assert left.witness.target_path == right.violated_target == ITEM


@pytest.mark.parametrize("grant_last", [False, True])
def test_sbpl_last_match_across_operation_levels(grant_last):
    grant = ir.SBPLRule("allow", "file-write-data", ir.SubpathFilter("/w"))
    deny = ir.SBPLRule("deny", "file-write*", ir.LiteralFilter(ITEM))
    ordered = (deny, grant) if grant_last else (grant, deny)
    lowered = _sbpl(ir.SBPLRule("allow", "file-read*"), *ordered)
    _compare((lowered, ast.parse_sbpl(lowered.sbpl.to_sbpl())), grant_last)


def test_stored_case_and_text_only_control():
    alias = "/w/DOCS/Item"
    world = replace(WORLD, aliases=((alias, ITEM),))
    rules = (ir.SBPLRule("allow", "file-read-data", ir.LiteralFilter(ITEM)),)
    stored = _sbpl(*rules, canonical=("/w", "/w/docs", ITEM))
    exact = _sbpl(*rules)
    for profile, name, status in ((stored, alias, "sat"), (exact, alias, "unsat"),
                                  (exact, ITEM, "sat")):
        result = bmc.check_access_reachable(POLICY, profile, name, Op.OPEN_READ, world=world)
        assert result.status == status
    spec = replace(SPEC, benign_read_paths=(alias,), benign_write_paths=())
    result = smt.verify_sbpl_non_vacuity(ast.parse_sbpl(stored.sbpl.to_sbpl()), spec)
    assert result.status == "SAT" and result.witness_steps[0].src_path == ITEM


@pytest.mark.parametrize("parent_last", [False, True])
def test_mount_shadowing(parent_last):
    parent, child = _bind("bind", "/w"), _bind("ro-bind", "/w/docs")
    order = (child, parent) if parent_last else (parent, child)
    _compare(_mounts(*order), parent_last)


def test_repeated_mount_and_final_remount():
    pair = _mounts(_bind("bind", "/w"), _bind("ro-bind", "/w/docs"),
                   _bind("bind", "/w/docs"), ir.BwrapMount("remount-ro", "/w/docs"))
    _compare(pair, False)


def test_private_directory_mask_on_prepared_view():
    # The BMC consumes a prepared tree. The local model prepares its view from host nodes.
    pair = _mounts(_bind("bind", "/w"), ir.BwrapMount("tmpfs", "/w/docs"),
                   ir.BwrapMount("remount-ro", "/w/docs"))
    view = replace(WORLD, initial=tuple(n for n in WORLD.initial if n.path != ITEM),
                   absent_paths=(ITEM,), free_file_slots=1)
    for path, status in ((EDIT, "sat"), (ITEM, "unsat")):
        left = bmc.check_access_reachable(POLICY, pair[0], path, Op.OPEN_READ, world=view)
        spec = replace(SPEC, benign_read_paths=(path,), benign_write_paths=())
        right = smt.verify_bwrap_non_vacuity(pair[1], spec)
        assert left.status == right.status.lower() == status
    assert bmc.check_access_reachable(POLICY, pair[0], EDIT, Op.OPEN_WRITE, world=view).sat
    assert smt.verify_bwrap_non_vacuity(pair[1], replace(SPEC, benign_read_paths=())).status == "SAT"
    assert bmc.check_p1_soundness(POLICY, pair[0], 1, world=view).unsat
    assert smt.verify_bwrap_p1(pair[1], SPEC, 1).status == "UNSAT"


@pytest.mark.parametrize("abi", range(1, 6))
@pytest.mark.parametrize("writable", [False, True])
def test_landlock_file_rights(abi, writable):
    rights = A.READ_FILE | (A.WRITE_FILE if writable else A.NONE)
    pair = _layer(abi, [(ITEM, rights, "file"), (EDIT, A.WRITE_FILE, "file")])
    _compare(pair, writable)


def test_missing_setup_rule_has_no_attachment():
    missing = "/w/missing"
    pair = _layer(5, [(ITEM, A.READ_FILE, "file"), (EDIT, A.WRITE_FILE, "file"),
                      (missing, A.from_all(5), "directory")], missing=(missing,))
    spec = replace(SPEC, nodes=(*NODES, (missing, "absent")))
    local = LandlockPolicy(pair[1], spec)
    assert local.attached[local.tree.id(missing)].as_long() == 0
    assert [r.path for r in pair[0].landlock.dropped_rules()] == [missing]
    _compare(pair, False, world=replace(WORLD, absent_paths=(missing,)), spec=spec)


def test_nested_read_masks_are_additive():
    """AUD-01. The child directory grant preserves the inherited file bit."""
    lowered, parsed = _layer(5, [("/w", A.READ_FILE, "directory"),
                                 ("/w/docs", A.READ_DIR, "directory")])
    for path, expected in ((EDIT, "sat"), (ITEM, "sat")):
        result = bmc.check_access_reachable(POLICY, lowered, path, Op.OPEN_READ, world=WORLD)
        assert result.status == expected
    spec = replace(SPEC, benign_read_paths=(EDIT, ITEM), benign_write_paths=())
    reads = smt.verify_landlock_non_vacuity(parsed, spec)
    assert reads.status == "SAT" and len(reads.witness_steps) == 2


@pytest.mark.parametrize("abi", [1, 2, 5])
@pytest.mark.parametrize("extra", [A.NONE, A.WRITE_FILE])
def test_refer_subset_and_same_parent_control(abi, extra):
    rights = A.MAKE_REG | A.REMOVE_FILE | (A.REFER if abi >= 2 else A.NONE)
    lowered, parsed = _layer(abi, [("/w/docs", rights, "directory"),
                                  ("/w/out", rights | extra, "directory")])
    other, sibling = "/w/out/item", "/w/docs/new"
    nodes = (*NODES, ("/w/out", "dir"))
    world = WorldSpec("move", tuple(NodeSpec(*n) for n in nodes), (other, sibling))
    spec = replace(SPEC, nodes=(*nodes, (other, "absent"), (sibling, "absent")))
    local = LandlockPolicy(parsed, spec)
    solver, fs, (step,), _ = bmc.BoundedModelChecker(world, POLICY, lowered).build(1)
    solver.add(step.op == Op.RENAME, step.arg1 == fs.paths.idx(ITEM))
    for dest, expected in ((sibling, z3.sat),
                           (other, z3.sat if abi >= 2 and not extra else z3.unsat)):
        src = local.tree.id(ITEM)
        request = Request(LocalOp.RENAME, src, local.tree.id(dest), 0, local.kinds[src], True)
        check = z3.Solver()
        check.add(request.feasible(local))
        assert check.check() == z3.sat
        check.add(local.permits(request))
        assert solver.check(step.arg2 == fs.paths.idx(dest)) == check.check() == expected


# Whole-tree transition checks. The unrestricted profile isolates filesystem effects.
OPEN = _sbpl(ir.SBPLRule("allow", "default"))
FREE = "/w/new"
OUT = "/w/out"
MOVED = OUT + "/archive"
TREE = replace(
    WORLD, initial=(*WORLD.initial, NodeSpec(OUT, "dir"), NodeSpec("/w/vol", "dir")),
    absent_paths=(FREE, MOVED, MOVED + "/item", "/w/docs/new", "/w/vol/new"),
    volumes=(("/w", 1), ("/w/vol", 2)),
    free_file_slots=1, free_dir_slots=1, symlink_slots=1, hardlink_slots=1,
)


def _pin(fs, sv, op, first, second=None):
    terms = [sv.op == op, sv.arg1 == fs.paths.idx(first)]
    if second is not None:
        terms.append(sv.arg2 == fs.paths.idx(second))
    return z3.And(terms)


def _trace(*operations):
    solver, fs, steps, _ = bmc.BoundedModelChecker(TREE, POLICY, OPEN).build(len(operations))
    for sv, args in zip(steps, operations, strict=True):
        solver.add(_pin(fs, sv, *args))
    assert solver.check() == z3.sat
    return solver, fs


def _entails(solver, *facts):
    # An inconsistent prefix cannot establish a frame invariant.
    assert solver.check() == z3.sat
    assert solver.check(z3.Not(z3.And(*facts))) == z3.unsat


OPERANDS = {
    Op.NOOP: (ITEM,), Op.OPEN_READ: (ITEM,), Op.OPEN_WRITE: (EDIT,),
    Op.CREATE_FILE: (FREE,), Op.MKDIR: (FREE,), Op.UNLINK: (EDIT,),
    Op.RENAME: (EDIT, FREE), Op.SYMLINK: (FREE, EDIT), Op.LINK: (FREE, EDIT),
    Op.FCNTL_OP: (EDIT,),
}


@pytest.mark.parametrize("op", bmc.OP_NAMES, ids=bmc.OP_NAMES.get)
def test_reachable_opcode_and_unrelated_frame(op):
    solver, fs = _trace((op, *OPERANDS[op]))
    unchanged = []
    changed = set()
    if op in (Op.OPEN_WRITE, Op.UNLINK, Op.RENAME):
        changed.add(fs.initial_path.index(fs.paths.idx(EDIT)))
    elif op in (Op.CREATE_FILE, Op.MKDIR, Op.SYMLINK, Op.LINK):
        changed.update({
            Op.CREATE_FILE: fs.free_file_nodes, Op.MKDIR: fs.free_dir_nodes,
            Op.SYMLINK: fs.symlink_nodes, Op.LINK: fs.hardlink_nodes,
        }[op])
    for n in range(fs.num_nodes):
        if n in changed:
            continue
        for field in (fs.exists, fs.parent, fs.nameid, fs.dirty, fs.canon,
                      fs.sym_target, fs.link_target):
            unchanged.append(field[0][n] == field[1][n])
        if fs.initial_path[n] != bmc.NONE:
            unchanged.append(fs.depth[0][n] == fs.depth[1][n])
    _entails(solver, *unchanged)


@pytest.mark.parametrize("bad,good", [
    ((Op.RENAME, "/w/docs", "/w/docs/new"), (Op.RENAME, "/w/docs", MOVED)),
    ((Op.RENAME, EDIT, "/w/vol/new"), (Op.RENAME, EDIT, FREE)),
    ((Op.LINK, FREE, "/w/docs"), (Op.LINK, FREE, ITEM)),
    ((Op.UNLINK, "/w/docs"), (Op.UNLINK, OUT)),
    ((Op.RENAME, ITEM, OUT), (Op.RENAME, ITEM, EDIT)),
    ((Op.RENAME, OUT, ITEM), (Op.RENAME, OUT, FREE)),
    ((Op.RENAME, OUT, "/w/docs"), (Op.RENAME, "/w/docs", OUT)),
], ids=["cycle", "volume", "directory-link", "nonempty", "file-over-dir",
        "dir-over-file", "nonempty-destination"])
def test_structural_guards(bad, good):
    solver, fs, (sv,), _ = bmc.BoundedModelChecker(TREE, POLICY, OPEN).build(1)
    assert solver.check(_pin(fs, sv, *good)) == z3.sat
    assert solver.check(_pin(fs, sv, *bad)) == z3.unsat


def test_two_writable_mounts_are_distinct():
    lowered, _ = _mounts(_bind("bind", "/w"), _bind("bind", OUT))
    solver, fs, (sv,), _ = bmc.BoundedModelChecker(TREE, POLICY, lowered).build(1)
    assert solver.check(_pin(fs, sv, Op.RENAME, EDIT, FREE)) == z3.sat
    assert solver.check(_pin(fs, sv, Op.CREATE_FILE, MOVED)) == z3.sat
    assert solver.check(_pin(fs, sv, Op.RENAME, EDIT, MOVED)) == z3.unsat


def test_subtree_depth_and_birth_identity_over_four_steps():
    new_item = MOVED + "/item"
    solver, fs = _trace((Op.RENAME, "/w/docs", MOVED), (Op.OPEN_READ, new_item),
                        (Op.RENAME, MOVED, "/w/docs"), (Op.OPEN_READ, ITEM))
    old, new = fs.paths.idx(ITEM), fs.paths.idx(new_item)
    child = fs.initial_path.index(old)
    folder = fs.initial_path.index(fs.paths.idx("/w/docs"))
    facts = []
    for t in range(5):
        away = t in (1, 2)
        parent = fs.occ(t, fs.paths.idx(OUT if away else "/w"))
        facts.extend([fs.occ(t, new if away else old) == child,
                      fs.occ(t, old if away else new) == bmc.NONE,
                      fs.parent[t][child] == folder, fs.parent[t][folder] == parent,
                      fs.depth[t][child] == (4 if away else 3), fs.canon[t][child] == old])
    _entails(solver, *facts)


def test_symlink_entry_moves_with_fixed_target():
    solver, fs = _trace((Op.SYMLINK, FREE, ITEM), (Op.RENAME, FREE, MOVED),
                        (Op.OPEN_READ, MOVED))
    link, = fs.symlink_nodes
    idx = fs.paths.idx
    _entails(solver, fs.occ(1, idx(FREE)) == link, fs.occ(2, idx(FREE)) == bmc.NONE,
             fs.occ(2, idx(MOVED)) == link, fs.parent[2][link] == fs.occ(2, idx(OUT)),
             fs.sym_target[2][link] == idx(ITEM), fs.canon[2][link] == idx(FREE),
             fs.resolve(2, idx(MOVED)) == fs.occ(0, idx(ITEM)))


def test_new_slot_lifetime():
    solver, fs = _trace((Op.CREATE_FILE, FREE), (Op.UNLINK, FREE),
                        (Op.CREATE_FILE, MOVED))
    slot, = fs.free_file_nodes
    idx = fs.paths.idx
    _entails(solver, fs.occ(1, idx(FREE)) == slot, fs.dirty[1][slot],
             fs.canon[1][slot] == idx(FREE), z3.Not(fs.exists[2][slot]),
             fs.parent[2][slot] == bmc.NONE, fs.occ(3, idx(MOVED)) == slot,
             fs.parent[3][slot] == fs.occ(3, idx(OUT)), fs.canon[3][slot] == idx(MOVED))


@pytest.mark.parametrize("backend", ["sbpl", "bwrap", "landlock"])
def test_p2_identical_and_distinct_judgments(backend):
    read = ir.SBPLRule("allow", "file-read*")
    write = ir.SBPLRule("allow", "file-write-data", ir.LiteralFilter(EDIT))
    left = _sbpl(read, write)
    parsed = ast.parse_sbpl(left.sbpl.to_sbpl())
    assert bmc.check_access_reachable(POLICY, left, EDIT, Op.OPEN_WRITE, world=WORLD).sat
    assert smt.verify_sbpl_non_vacuity(parsed, SPEC).status == "SAT"
    for writable, expected in ((True, "UNSAT"), (False, "SAT")):
        if backend == "sbpl":
            peer = left if writable else _sbpl(read)
            other = ast.parse_sbpl(peer.sbpl.to_sbpl())
        elif backend == "bwrap":
            extra = [_bind("bind", EDIT)] if writable else []
            peer, other = _mounts(_bind("ro-bind", "/w"), *extra)
        else:
            rights = A.READ_FILE | (A.WRITE_FILE if writable else A.NONE)
            peer, other = _layer(5, [("/w", A.READ_DIR | A.READ_FILE, "directory"),
                                     (EDIT, rights, "file")])
        if writable:
            _compare((peer, other), False)
        whole = bmc.check_p2_equivalence(POLICY, left, peer, 1, world=WORLD)
        local = smt.verify_p2_equivalence(parsed, "sbpl", other, backend, SPEC, 1)
        assert whole.status.upper() == local.status == expected


def test_local_frame_obligation_and_no_observations():
    raw = ast.parse_sbpl('''(allow file-read*)
        (allow file-write-data (literal "/w/edit"))
        (allow file-write-unlink (literal "/w/docs"))
        (allow file-write-create (literal "/w/new"))''')
    spec = replace(SPEC, nodes=(*NODES, (FREE, "absent")))
    assert smt.verify_sbpl_non_vacuity(raw, spec).status == "SAT"
    assert smt.verify_sbpl_p1(raw, spec, 1).status == "UNSAT"
    result = smt.verify_sbpl_p1(raw, spec, 2)
    assert result.status == "UNKNOWN" and "ancestor" in result.detail
    empty = replace(spec, protected_write_paths=())
    assert smt.verify_sbpl_p1(raw, empty, 1).status == "UNKNOWN"


# Regression checks for D1–D4.
@pytest.mark.parametrize("forward, reverse, expected", [
    ("unknown", "unsat", "unknown"),
    ("unsat", "unknown", "unknown"),
    ("unknown", "unknown", "unknown"),
    ("unsat", "unsat", "unsat"),
    ("sat", "unknown", "sat"),
    ("unknown", "sat", "sat"),
    ("sat", "unsat", "sat"),
    ("unsat", "sat", "sat"),
    ("sat", "sat", "sat"),
    ("unknown", None, "unknown"),
    ("unsat", None, "unsat"),
    ("sat", None, "sat"),
])
def test_p2_unknown_aggregation_record(monkeypatch, forward, reverse, expected):
    """D1. Check all directional verdicts independently of solver timing."""
    outcomes = {"a_minus_b": ("A", forward)}
    if reverse is not None:
        outcomes["b_minus_a"] = ("B", reverse)

    def scripted_search(self, name, goal, max_k, **kwargs):
        profile = self.ir.name
        status = forward if profile == "A" else reverse
        assert status is not None
        witness = (bmc.WitnessTrace(name, self.ir.backend, profile, 1, 1.0)
                   if status == "sat" else None)
        return bmc.BMCResult(name, status, max_k, 1.0, profile=profile, witness=witness,
                             detail=f"reason-{profile}" if status == "unknown" else "",
                             per_k_ms={1: 1.0})

    monkeypatch.setattr(bmc.BoundedModelChecker, "search", scripted_search)
    both = reverse is not None
    verdict = bmc.check_p2_equivalence(
        POLICY, replace(OPEN, name="A"), replace(OPEN, name="B"), 1, world=WORLD,
        both_directions=both,
    )
    assert verdict.status == expected
    assert verdict.per_k_ms == {1: float(len(outcomes))}
    assert verdict.solve_time_ms == len(outcomes)
    assert ("agree" in verdict.detail) == (both and expected == "unsat")
    directions = json.loads(json.dumps(verdict.to_dict()))["directional_results"]
    assert directions.keys() == outcomes.keys()
    for key, (profile, status) in outcomes.items():
        result = directions[key]
        assert result["profile"] == profile and result["status"] == status
        assert result["per_k_ms"] == {"1": 1.0}
        if status == "sat":
            assert result["witness"]["profile"] == profile
        if status == "unknown":
            assert result["detail"] == f"reason-{profile}"
            if expected == "unknown":
                assert key in verdict.detail and result["detail"] in verdict.detail
    if expected == "sat":
        assert verdict.witness.profile == ("A" if forward == "sat" else "B")
        assert verdict.witness.direction.startswith(verdict.witness.profile + " accepts")
    else:
        assert verdict.witness is None


def test_p2_witness_preference_preserves_unlink_only_divergence():
    """A data-access tie-break must never suppress a metadata-only witness."""
    unlink = ir.SBPLRule("allow", "file-write-unlink", ir.LiteralFilter(EDIT))
    write = ir.SBPLRule("allow", "file-write-data", ir.LiteralFilter(EDIT))
    for host, expected in ((_sbpl(unlink), "UNLINK"), (_sbpl(unlink, write), "OPEN_WRITE")):
        verdict = bmc.check_p2_equivalence(POLICY, host, _sbpl(), 1, world=WORLD)
        assert verdict.sat and verdict.directional_results["b_minus_a"].unsat
        step, = verdict.witness.steps
        assert (step.operation, step.path) == (expected, EDIT)


def test_empty_search_interval_record():
    """D2. Reject invalid bounds and actually check F0 when requested."""
    checker = bmc.BoundedModelChecker(WORLD, POLICY, OPEN)

    def goal(fs, steps, k):
        return z3.Or([sv.op == Op.OPEN_READ for sv in steps])

    assert checker.search("read", goal, 1).sat
    for low, high in ((2, 1), (-1, 1), (0, -1), (-2, -1)):
        with pytest.raises(ValueError, match="min_k.*max_k"):
            checker.search("read", goal, high, min_k=low)

    empty = checker.search("read", goal, 0, min_k=0)
    assert empty.unsat and empty.per_k_ms.keys() == {0}
    read = checker.search("read", goal, 1, min_k=0)
    assert read.sat and read.k == 1 and read.per_k_ms.keys() == {0, 1}

    def present(fs, steps, k):
        assert k == 0 and steps == []
        return fs.occ(k, fs.paths.idx(ITEM)) != bmc.NONE

    initial = checker.search("present", present, 0, min_k=0)
    assert initial.sat and initial.k == 0 and initial.per_k_ms.keys() == {0}
    assert initial.witness.steps == []
    assert initial.witness.initial_state == initial.witness.final_state


def test_implicit_parent_construction_record():
    """D3. Compare fallback construction with the explicit world for a nested literal."""
    profile = _sbpl(ir.SBPLRule("allow", "file-read-data", ir.LiteralFilter(ITEM)))
    assert bmc.check_access_reachable(POLICY, profile, ITEM, Op.OPEN_READ, world=WORLD).sat
    assert bmc.check_access_reachable(POLICY, profile, ITEM, Op.OPEN_READ).sat
    derived = bmc.derive_world(POLICY, profile)
    assert derived.initial == (NodeSpec("/w", "dir"), NodeSpec("/w/docs", "dir"), NodeSpec(ITEM))
    deep = replace(POLICY, read_deny=("literal:/w/a/b/c",), nonexistent_targets=(FREE,))
    nodes = bmc.derive_world(deep, profile).initial
    assert NodeSpec("/w/a", "dir") in nodes and NodeSpec("/w/a/b", "dir") in nodes
    assert all(n.path != FREE for n in nodes)
    with pytest.raises(ValueError, match="absent.*'/w/docs'.*'/w/docs/item'"):
        bmc.derive_world(replace(POLICY, nonexistent_targets=("/w/docs/",)), profile)
    with pytest.raises(ValueError, match="absent.*'/w/a'.*'/w/a/b/c'"):
        bmc.derive_world(replace(deep, nonexistent_targets=("/w/a",)), profile)
    explicit = WorldSpec("conflict", (NodeSpec("/w", "dir"), NodeSpec(ITEM)),
                         absent_paths=("/w/docs",))
    with pytest.raises(ValueError, match="absent.*'/w/docs'.*'/w/docs/item'"):
        bmc.SymbolicFilesystem(explicit, 0)


def test_link_write_witness_identity_record():
    """D4. Cross-check the reported object against the actual dirty-bit update."""
    ops = ((Op.LINK, FREE, EDIT), (Op.OPEN_WRITE, FREE))
    solver, fs = _trace(*ops)
    target = fs.initial_path.index(fs.paths.idx(EDIT))
    alias, = fs.hardlink_nodes
    _entails(solver, fs.link_target[1][alias] == target, z3.Not(fs.dirty[1][target]),
             fs.dirty[2][target], fs.dirty[1][alias] == fs.dirty[2][alias])

    def goal(fs, steps, k):
        return z3.And(*[_pin(fs, sv, *args) for sv, args in zip(steps, ops, strict=True)])

    policy = replace(POLICY, write_deny=(EDIT,))
    result = bmc.BoundedModelChecker(TREE, policy, OPEN).search("write", goal, 2, min_k=2)
    assert result.sat and result.witness.target_path == EDIT
    link, write = result.witness.steps
    assert link.inode == alias != target and link.argument == EDIT
    assert write.path == link.path == FREE
    assert write.inode == target and write.effect == f"marks inode#{target} modified"
    assert result.witness.to_dict()["steps"][-1]["inode"] == target


# Bounded regression obligations from the second soundness audit.
@pytest.mark.parametrize("child", [False, True])
def test_aud01_parent_write_survives_child_read(child):
    grants = [("/w/docs", A.WRITE_FILE, "directory")]
    if child:
        grants.append((ITEM, A.READ_FILE, "file"))
    lowered, parsed = _layer(5, grants)
    result = bmc.check_access_reachable(POLICY, lowered, ITEM, Op.OPEN_WRITE, world=WORLD)
    assert result.sat and "WRITE_FILE granted" in result.witness.steps[0].permitted_by
    spec = replace(SPEC, benign_read_paths=(), benign_write_paths=(ITEM,))
    assert smt.verify_landlock_non_vacuity(parsed, spec).status == "SAT"
    for whole, local in ((bmc.check_p1_soundness, smt.verify_landlock_p1),
                         (bmc.check_p3_canonical_closure, smt.verify_landlock_p3)):
        left, right = whole(POLICY, lowered, 1, world=WORLD), local(parsed, spec, 1)
        assert left.status.upper() == right.status == "SAT"
        assert left.witness.target_path == right.violated_target == ITEM


def test_aud01_hardened_grants_agree_on_the_same_observations():
    case = case_hardened_sound_profiles()
    lowered = case.ir("landlock")
    profile = lowered.landlock
    names = case.policy.protected_canonical_paths
    policy = replace(case.policy, write_deny=names)
    nodes = tuple((n.path, n.kind) for n in case.world.initial)
    slots = tuple((p, "absent") for p in case.world.absent_paths)
    kinds = dict(nodes)
    spec = smt.SymbolicFsSpec(
        policy.workspace_root, policy.extra_writable_roots, nodes + slots,
        protected_write_paths=names, canonical_integrity_paths=names,
        benign_read_paths=names, benign_write_paths=(case.metadata["non_vacuity_write"],),
    )
    grants = [(r.path, A(r.access_mask), "file" if kinds.get(r.path) == "file" else "directory")
              for r in profile.installed_rules()]
    _, parsed = _layer(profile.abi_version, grants, handled=A(profile.handled_access_fs))
    assert smt.verify_landlock_non_vacuity(parsed, spec).status == "SAT"
    for whole, local in ((bmc.check_p1_soundness, smt.verify_landlock_p1),
                         (bmc.check_p3_canonical_closure, smt.verify_landlock_p3)):
        assert whole(policy, lowered, 1, world=case.world).unsat
        assert local(parsed, spec, 1).status == "UNSAT"


@pytest.mark.parametrize("change", [
    {"initial": (*WORLD.initial, NodeSpec("/w//docs/item/"))},
    {"initial": (NodeSpec("/w"), NodeSpec(EDIT))},
    {"initial": (NodeSpec("/"),)},
    {"initial": (NodeSpec(ITEM),)},
    {"initial": (NodeSpec("relative"),)},
    {"initial": (NodeSpec("/bad", "invalid"),)},
    {"absent_paths": (ITEM,)},
    {"absent_paths": (FREE, FREE + "/")},
    {"aliases": ((EDIT, ITEM),)},
    {"aliases": ((FREE, "/unknown"),)},
    {"aliases": ((FREE, ITEM), (FREE, EDIT))},
    {"free_file_slots": -1},
    {"free_dir_slots": -1},
    {"max_depth_slack": -1},
])
def test_aud02_reject_inconsistent_world(change):
    with pytest.raises(ValueError):
        bmc.check_p1_soundness(POLICY, OPEN, 1, world=replace(WORLD, **change))


def test_aud02_initial_constraints_checked_before_search(monkeypatch):
    initial = bmc.SymbolicFilesystem.initial_state
    monkeypatch.setattr(bmc.SymbolicFilesystem, "initial_state",
                        lambda fs: [*initial(fs), z3.Not(fs.exists[0][0])])
    with pytest.raises(ValueError, match="initial state.*unsatisfiable"):
        bmc.check_p1_soundness(POLICY, OPEN, 1, world=WORLD)


@pytest.mark.parametrize("targets", [(), (FREE,), (ITEM, FREE), ("",)])
def test_aud02_reject_empty_and_partially_mapped_p3(targets):
    with pytest.raises(ValueError, match="P3"):
        bmc.check_p3_canonical_closure(replace(POLICY, protected_canonical_paths=targets),
                                       OPEN, 1, world=WORLD)


@pytest.mark.parametrize("occupied", [False, True])
def test_aud03_clean_rename_changes_binding_and_hits_both_goals(occupied):
    dest = ITEM if occupied else FREE
    world = WORLD if occupied else replace(WORLD, absent_paths=(FREE,))
    policy = replace(POLICY, write_deny=(dest,), protected_canonical_paths=(dest,))
    checker = bmc.BoundedModelChecker(world, policy, OPEN)
    solver, fs, (sv,), _ = checker.build(1)
    solver.add(_pin(fs, sv, Op.RENAME, EDIT, dest))
    src, dst = fs.paths.idx(EDIT), fs.paths.idx(dest)
    old, moved = fs.occ(0, dst), fs.occ(0, src)
    _entails(solver, fs.occ(1, src) == bmc.NONE, fs.occ(1, dst) == moved,
             z3.Not(fs.select_node_bool(moved, fs.dirty[1])),
             z3.Not(fs.select_node_bool(old, fs.exists[1])),
             checker.policy_violation(fs, 0, sv), checker.canonical_closure_breach(fs, 1))
    if not occupied:
        # With no allocation slots a rename is the only possible witness.
        for verify in (bmc.check_p1_soundness, bmc.check_p3_canonical_closure):
            result = verify(policy, OPEN, 1, world=world)
            assert result.sat and result.witness.target_path == dest
            step, = result.witness.steps
            assert (step.operation, step.argument) == ("RENAME", dest)


def test_aud03_replacement_requires_removal_and_clean_return_preserves_p3():
    profile = _sbpl(ir.SBPLRule("allow", "default"),
                    ir.SBPLRule("deny", "file-write-unlink", ir.LiteralFilter(ITEM)))
    solver, fs, (sv,), _ = bmc.BoundedModelChecker(TREE, POLICY, profile).build(1)
    assert solver.check(_pin(fs, sv, Op.RENAME, EDIT, FREE)) == z3.sat
    assert solver.check(_pin(fs, sv, Op.RENAME, EDIT, ITEM)) == z3.unsat
    checker = bmc.BoundedModelChecker(TREE, POLICY, OPEN)
    solver, fs, steps, _ = checker.build(2)
    solver.add(_pin(fs, steps[0], Op.RENAME, ITEM, FREE),
               _pin(fs, steps[1], Op.RENAME, FREE, ITEM))
    _entails(solver, checker.policy_violation(fs, 0, steps[0]),
             z3.Not(checker.canonical_closure_breach(fs, 2)))


@pytest.mark.parametrize("op,bit", [(Op.MKDIR, A.MAKE_DIR), (Op.CREATE_FILE, A.MAKE_REG),
                                    (Op.SYMLINK, A.MAKE_SYM)])
def test_aud08_creation_uses_requested_kind(op, bit):
    world = replace(WORLD, absent_paths=(FREE,), free_dir_slots=1, free_file_slots=1,
                    symlink_slots=1)
    spec = replace(SPEC, nodes=(*NODES, (FREE, "absent")))
    lowered, parsed = _layer(5, [("/w", bit, "directory")])
    local = LandlockPolicy(parsed, spec)
    src = local.tree.id(FREE)
    for candidate in (Op.MKDIR, Op.CREATE_FILE, Op.SYMLINK):
        result = bmc.check_access_reachable(POLICY, lowered, FREE, candidate, world=world)
        request = Request(LocalOp[bmc.OP_NAMES[candidate]], src, src, 0, local.kinds[src], False)
        solver = z3.Solver()
        solver.add(request.feasible(local), local.permits(request))
        assert result.sat == (solver.check() == z3.sat) == (candidate == op)
        if result.sat:
            assert bit.name in result.witness.steps[0].permitted_by


def test_aud08_directory_kind_follows_creation_and_move():
    for profile in (
        _sbpl(ir.SBPLRule("allow", "file-write*", ir.VnodeTypeFilter("DIRECTORY"))),
        _layer(5, [("/w", A.MAKE_DIR | A.REMOVE_DIR, "directory")])[0],
    ):
        solver, fs, steps, _ = bmc.BoundedModelChecker(TREE, POLICY, profile).build(3)
        # Move a newly created directory to another initially empty leaf in /w.
        solver.add(_pin(fs, steps[0], Op.UNLINK, OUT),
                   _pin(fs, steps[1], Op.MKDIR, FREE),
                   _pin(fs, steps[2], Op.RENAME, FREE, OUT))
        assert solver.check() == z3.sat
        assert bmc.check_access_reachable(POLICY, profile, FREE, Op.CREATE_FILE, world=TREE).unsat


@pytest.mark.parametrize("abi,handled,granted,allowed", [
    (1, True, True, False), (2, False, True, False), (5, True, False, False),
    (2, True, True, True), (5, True, True, True),
])
@pytest.mark.parametrize("op", [Op.RENAME, Op.LINK])
def test_aud08_refer_for_both_transfers(abi, handled, granted, allowed, op):
    rights = A.MAKE_REG | A.REMOVE_FILE | (A.REFER if granted else A.NONE)
    mask = A.from_all(5) if handled else A.from_all(5) & ~A.REFER
    lowered, parsed = _layer(abi, [("/w", rights, "directory")], handled=mask)
    # Explicitly exercise the IR's historical default, even with stale REFER bits.
    lowered.landlock.unhandled_refer_mode = "unrestricted"
    solver, fs, (sv,), _ = bmc.BoundedModelChecker(TREE, POLICY, lowered).build(1)
    local = LandlockPolicy(parsed, replace(SPEC, nodes=(*NODES, (FREE, "absent"),
                                                       ("/w/docs/new", "absent"))))
    for dest, ok in ((FREE, allowed), ("/w/docs/new", True)):
        operands = (ITEM, dest) if op == Op.RENAME else (dest, ITEM)
        src = local.tree.id(ITEM)
        request = Request(LocalOp[bmc.OP_NAMES[op]], src, local.tree.id(dest), 0,
                          local.kinds[src], True)
        other = z3.Solver()
        other.add(request.feasible(local), local.permits(request))
        expected = z3.sat if ok else z3.unsat
        assert solver.check(_pin(fs, sv, op, *operands)) == other.check() == expected


@pytest.mark.parametrize("abi,mask", [(0, 1), (6, 1), (5, -1)])
def test_aud08_unsupported_abi_and_negative_mask(abi, mask):
    profile = ir.LandlockProfile(abi_version=abi, handled_access_fs=mask)
    with pytest.raises(ValueError, match="ABI|mask"):
        bmc.BoundedModelChecker(WORLD, POLICY, ir.UnifiedSandboxIR(
            "invalid", "landlock", landlock=profile)).build(1)


@pytest.mark.parametrize("pattern,paths", [
    (r"/w/\*", ("/w/*", "/w/x", "/w/*\n")),
    (r"/w/\?\{a\,b\}\\", ("/w/?{a,b}\\", "/w/x")),
    (r"/w/{a\,b,\*,{c,d}}", ("/w/*", "/w/a,b", "/w/c", "/w/x")),
    ("/w/**/a", ("/w/a", "/w/a\n", "/w/b\nc/a", "/w/\n/a")),
    ("/w/**/**", ("/w", "/w/x", "/w/a\n/b")),
    ("/**", ("/", "/\n", "/w/a\n")),
    ("/*", ("/", "/a", "/a/b")),
])
def test_aud09_globs_agree_with_residuals(pattern, paths):
    reference = ResidualAutomaton([Glob(pattern)])
    for path in paths:
        assert ir.pattern_matches(pattern, path) == reference.membership(path)[0]
    assert ir.glob_to_regex(pattern).endswith(r"\Z")


def test_aud09_read_exception_is_not_a_write_exception():
    policy = replace(POLICY, read_deny=("subpath:/w/docs",), read_allow=(ITEM,))
    assert policy.read_allowed(ITEM) and not policy.read_denied(ITEM)
    assert policy.deny_reason(ITEM, write=False) is None
    assert policy.write_denied(ITEM) and not policy.write_allowed(ITEM)
    assert policy.read_denied("/w/docs/other") and policy.read_allowed(EDIT)
    assert not replace(policy, read_baseline=()).read_allowed(EDIT)
    assert ir.PolicySpec.from_dict(policy.to_dict()) == policy
    read = _sbpl(ir.SBPLRule("allow", "file-read-data", ir.LiteralFilter(ITEM)))
    assert bmc.check_p1_soundness(policy, read, 1, world=WORLD).unsat
    assert bmc.check_p1_soundness(replace(policy, read_allow=()), read, 1, world=WORLD).sat


def test_aud10_exact_witness_target_and_step():
    policy = replace(POLICY, protected_canonical_paths=(ITEM, EDIT), write_deny=(ITEM, EDIT))
    profile = _sbpl(ir.SBPLRule("allow", "file-write-data", ir.LiteralFilter(EDIT)))
    for check in (bmc.check_p1_soundness, bmc.check_p3_canonical_closure):
        result = check(policy, profile, 1, world=WORLD)
        assert result.witness.target_path == EDIT
        step, = result.witness.steps
        assert (step.operation, step.path) == ("OPEN_WRITE", EDIT)
    result = bmc.check_p1_soundness(policy, profile, 2, min_k=2, world=WORLD)
    hit = result.witness.steps[result.witness.hit_step - 1]
    assert hit.operation == "OPEN_WRITE" and hit.path == result.witness.target_path == EDIT


@pytest.mark.parametrize("commands,requested,allowed", [
    ((80, 110), 110, False), ((80, 110), 80, True), ((110, 80), 80, True),
    ((110,), 80, False), ((), 80, True),
])
def test_aud10_fcntl_requested_command_and_domain(commands, requested, allowed):
    profile = _sbpl(ir.SBPLRule("allow", "system-fcntl", ir.FcntlCommandFilter((80,))))
    result = bmc.check_access_reachable(POLICY, profile, ITEM, Op.FCNTL_OP, world=WORLD,
                                        fcntl_command=requested, fcntl_commands=commands)
    assert result.sat == allowed
    if allowed:
        step, = result.witness.steps
        assert step.command_id == requested and step.argument == f"cmd={requested}"
        assert result.witness.target_path == step.path == ITEM
        assert result.witness.hit_step == 1


def test_aud10_replay_rejects_corrupt_step_and_observation():
    checker = bmc.BoundedModelChecker(TREE, POLICY, OPEN, fcntl_commands=(80, 110))
    solver, fs, steps, sem = checker.build(2)
    rename, command = steps
    solver.add(_pin(fs, rename, Op.RENAME, EDIT, ITEM),
               _pin(fs, command, Op.FCNTL_OP, ITEM), command.cmd == 1)
    assert solver.check() == z3.sat
    model = solver.model()
    hits = checker.policy_observations(fs, 0, rename)
    trace = checker._extract("P1", model, fs, steps, sem, 2, 0, hits)
    assert trace.target_path == ITEM and trace.hit_step == 1
    assert trace.steps[1].command_id == 110
    for t, changes in (
        (0, {"operation": "UNLINK"}), (0, {"path": ITEM}),
        (0, {"argument": FREE}), (0, {"inode": 0}),
        (1, {"command_id": 80, "argument": "cmd=80"}), (1, {"argument": "cmd=80"}),
    ):
        with pytest.raises(ValueError, match="witness"):
            checker._validate_step(model, fs, t, steps[t], replace(trace.steps[t], **changes),
                                   (80, 110))
    for changes in ({"target_path": EDIT}, {"hit_step": 2}):
        with pytest.raises(ValueError, match="witness"):
            checker._validate_observation(model, fs, hits, replace(trace, **changes))


def test_aud02_empty_exclusion_coverage_is_labeled():
    empty = replace(POLICY, write_deny=())
    result = bmc.check_p1_soundness(empty, OPEN, 1, world=WORLD)
    assert result.unsat and "empty coverage" in result.detail


def test_aud09_quoted_literal_in_derived_world():
    policy = replace(POLICY, write_deny=(r"/w/\*",), protected_canonical_paths=())
    result = bmc.check_p1_soundness(policy, OPEN, 1)
    assert result.sat and result.witness.target_path == "/w/*"


# Structured input and serialization.
def test_nested_filters_parameters_and_comments():
    expr = '(subpath (param "BASE"))'
    for _ in range(12):
        expr = f'(require-all (require-any {expr} (literal "/other")) (require-not (literal "/x")))'
    text = f'''(allow file-read-data ; ignore the unmatched close )
        file-read-metadata {expr} (with message (param "LABEL")))'''
    params = {"BASE": "/w/docs", "LABEL": "text; (one)"}
    parsed = ast.parse_sbpl(text, params=params)
    rule, = parsed.rules
    assert rule.operations == ["file-read-data", "file-read-metadata"]
    assert [(m.kind, m.value) for m in rule.modifiers] == [("message", params["LABEL"])]
    node, = rule.filters
    for _ in range(12):
        assert node.kind == "require-all"
        choice, negation = node.children
        assert choice.kind == "require-any" and choice.children[1].value == "/other"
        assert negation.kind == "require-not" and negation.children[0].value == "/x"
        node = choice.children[0]
    assert (node.kind, node.param_name, node.value) == ("subpath", "BASE", "/w/docs")
    assert ast.parse_sbpl(render_sbpl(parsed), params=params).rules == parsed.rules


def test_string_and_regex_escape_dialects():
    text = r'''(allow file-read* (literal "/w/a;\\" "b\"c\t\n") (regex #"^/w/a;\d+\.txt\n$"))'''
    profile = ast.parse_sbpl(text)
    literal, regex = profile.rules[0].filters
    assert literal.values == ["/w/a;\\", 'b"c\t\n']
    assert regex.is_regex_literal and regex.value == r"^/w/a;\d+\.txt\n$"
    rendered = render_sbpl(profile)
    # Raw SBPL #"..." must serialize single backslashes verbatim (no parser/renderer bug cancellation).
    assert r'#"^/w/a;\d+\.txt\n$"' in rendered
    again = ast.parse_sbpl(rendered)
    assert again.rules[0].filters == [literal, regex]
    # Double-escaped raw regex #"..." preserves \\ verbatim, matching literal backslash (GEM-10).
    doubled = ast.parse_sbpl(r'(deny file-read* (regex #"^/w/\\.env$"))')
    assert doubled.rules[0].filters[0].value == r"^/w/\\.env$"
    assert r'#"^/w/\\.env$"' in render_sbpl(doubled)


@pytest.mark.parametrize("text", ['(allow file* (literal "x)', '(deny file* (regex #"x)',
                                  "(allow file* (require-all)", ")"])
def test_unfinished_forms(text):
    with pytest.raises(ast.SBPLParseError):
        ast.parse_sbpl(text)


def test_unresolved_binding_is_not_a_proof():
    parsed = ast.parse_sbpl('(allow file-read* (literal (param "FILE")))')
    assert smt.verify_sbpl_p1(parsed, SPEC).status == "UNKNOWN"
    plan = harden_sbpl(parsed)
    assert plan.rejected and "UNBOUND_PARAMS" in {d.code for d in plan.diagnostics}


def test_bwrap_one_shot_modifiers_and_separator():
    argv = ["bwrap", "--bind", "/w", "/w", "--perms", "0710", "--size", "8192",
            "--tmpfs", "/w", "--remount-ro", "/w", "--", "tool", "--tmpfs", "value", "--"]
    profile = ast.parse_bwrap_argv(argv)
    assert [(m.order, m.op, m.dest, m.perms, m.size) for m in profile.mounts] == [
        (0, "--bind", "/w", None, None), (1, "--tmpfs", "/w", "0710", 8192),
        (2, "--remount-ro", "/w", None, None),
    ]
    assert profile.command == ["tool", "--tmpfs", "value", "--"]
    assert render_bwrap_argv(profile) == argv


@pytest.mark.parametrize("argv", [["--size", "small"], ["--bind", "/w"], ["--perms"],
                                  ["--remount-ro"]])
def test_bwrap_argument_errors(argv):
    with pytest.raises(ast.BwrapParseError):
        ast.parse_bwrap_argv(argv)


@pytest.mark.parametrize("abi,whole,file", [
    (1, 0x1FFF, 0x0007), (2, 0x3FFF, 0x0007), (3, 0x7FFF, 0x4007),
    (4, 0x7FFF, 0x4007), (5, 0xFFFF, 0xC007),
])
def test_compiled_abi_masks_and_target_kinds(tmp_path, abi, whole, file):
    root = tmp_path.resolve()
    leaf = root / "item"
    leaf.touch()
    prepared = ast.compile_landlock_policy(read_write=[str(root), str(leaf)], abi_version=abi)
    assert prepared.enforced and prepared.handled_access_fs == whole
    assert [(r.target_kind, r.access_mask) for r in prepared.rules] == [
        ("directory", whole), ("file", file),
    ]
    assert int(ast.tailor_access_for_target(A(whole), "device", abi)) == file
    assert ast.ExtractedLandlockProfile.from_dict(prepared.to_dict()) == prepared


@pytest.mark.parametrize("strict", [False, True])
def test_missing_target_preparation(tmp_path, strict):
    root = tmp_path.resolve()
    profile = ast.compile_landlock_policy(
        read_only=[str(root), str(root / "missing")],
        compatibility="hard_requirement" if strict else "best_effort",
    )
    skipped, = profile.skipped_paths
    assert skipped.reason == "not_found" and skipped.fatal is strict
    assert profile.enforced is not strict and bool(profile.fatal_error) is strict
    assert harden_landlock(profile).rejected


# Hardening and L3. Call each public pass again on its serialized, reloaded output.
def _check_plan(raw, transform, decode, spec):
    original = raw.to_dict()
    plan = transform(raw)
    assert not plan.rejected and plan.idempotent_verified
    assert raw.to_dict() == original
    restored = decode(plan.rendered_artifact)
    assert restored == plan.hardened_profile
    repeated = transform(restored)
    assert not repeated.rejected and repeated.rendered_artifact == plan.rendered_artifact
    check_benign = {
        "sbpl": smt.verify_sbpl_non_vacuity, "bwrap": smt.verify_bwrap_non_vacuity,
        "landlock": smt.verify_landlock_non_vacuity,
    }[plan.backend]
    for profile in (raw, restored):
        assert check_benign(profile, spec).status == "SAT"
    assert smt.verify_no_new_grants(raw, restored, plan.backend, spec, max_k=4).status == "UNSAT"
    # Reversing the relation checks that the transformation actually restricted a judgment.
    assert smt.verify_no_new_grants(restored, raw, plan.backend, spec, max_k=4).status == "SAT"
    return restored


def test_sbpl_conflicts_and_overlapping_globs():
    profile = ast.parse_sbpl('''(deny default)
        (deny file-write-data (literal "/w/docs/item"))
        (allow file-read* file-write* (subpath "/w"))''')
    patterns = ["/w/{docs,work}/**/{item,part?}", "/w/**/docs/**/item"]

    def transform(raw):
        return harden_sbpl(raw, protected_patterns=patterns)

    normalized = _check_plan(profile, transform, ast.parse_sbpl, SPEC)
    assert smt.verify_sbpl_p1(normalized, SPEC, 1).status == "UNSAT"


def test_bwrap_repeated_masks():
    _, raw = _mounts(_bind("bind", "/w"), _bind("ro-bind", "/w/docs"),
                     _bind("bind", "/w/docs"))

    def transform(profile):
        return harden_bwrap(profile, mask_paths=["/w/docs", "/w/docs"])

    normalized = _check_plan(raw, transform, ast.parse_bwrap_argv, SPEC)
    assert all(m.is_readonly for m in normalized.mounts_for_dest("/w/docs"))
    assert smt.verify_bwrap_p1(normalized, SPEC, 1).status == "UNSAT"


def test_empty_mount_list_has_no_benign_certificate():
    empty = ast.parse_bwrap_argv(["bwrap", "--", "tool"])
    plan = harden_bwrap(empty)
    assert not plan.rejected and plan.idempotent_verified
    assert plan.hardened_profile == empty == ast.parse_bwrap_argv(plan.rendered_artifact)
    assert smt.verify_bwrap_non_vacuity(empty, SPEC).status == "UNSAT"
    _, present = _mounts(_bind("bind", "/w"))
    assert smt.verify_bwrap_non_vacuity(present, SPEC).status == "SAT"
    report = smt.certify_hardening(empty, lambda p: harden_bwrap(p), "bwrap", SPEC)
    assert not report.rejected and not report.certified
    assert report.after_p1.status == report.after_p3.status == report.monotonicity.status == "UNSAT"
    assert report.non_vacuity.status == "UNSAT"


def test_landlock_fixed_point_and_high_bits(tmp_path):
    root = tmp_path.resolve()
    item, edit = root / "item", root / "edit"
    item.touch()
    edit.touch()
    raw = ast.compile_landlock_policy(read_write=[str(item), str(edit)], abi_version=3)
    raw = replace(raw, handled_access_fs=raw.handled_access_fs | (1 << 20),
                  rules=[replace(r, access_mask=r.access_mask | (1 << 20)) for r in raw.rules])
    spec = smt.SymbolicFsSpec(
        str(root), nodes=((str(item), "file"), (str(edit), "file")),
        protected_write_paths=(str(item),), benign_read_paths=(str(item),),
        benign_write_paths=(str(edit),),
    )

    def transform(profile):
        return harden_landlock(profile, protected_paths=[item, item])

    normalized = _check_plan(raw, transform, ast.ExtractedLandlockProfile.from_dict, spec)
    assert normalized.handled_access_fs == 0x7FFF
    assert [r.access_mask for r in normalized.rules] == [0x0005, 0x4007]
    assert smt.verify_landlock_p1(normalized, spec, 1).status == "UNSAT"


@pytest.mark.parametrize("abi", [0, 6])
def test_unknown_abi_and_negative_masks(abi):
    _, profile = _layer(5, [(ITEM, A.READ_FILE, "file")])
    with pytest.raises(ValueError, match="ABIs"):
        harden_landlock(profile, abi_version=abi)
    for invalid in (replace(profile, abi_version=abi), replace(profile, handled_access_fs=-1),
                    replace(profile, rules=[replace(profile.rules[0], access_mask=-1)])):
        assert smt.verify_landlock_p1(invalid, SPEC).status == "UNKNOWN"


SELECTORS = (
    Glob("/w/**/{a,{b,ab}}/**/{x,x?}"),
    Glob("/w/{a*,b}/**/**/x"),
    Glob("/w/**/{a,ab}/**"),
    Literal("/w/a/x"),
    Subpath("/w/a"),
)


def _reference(word):
    """Direct component predicates for SELECTORS, independent of the automaton."""
    if word[:1] != ("w",):
        return (False,) * len(SELECTORS)
    return (
        any(name in {"a", "b", "ab"} for name in word[1:-1])
        and word[-1].startswith("x") and len(word[-1]) <= 2,
        len(word) >= 3 and (word[1].startswith("a") or word[1] == "b") and word[-1] == "x",
        any(name in {"a", "ab"} for name in word[1:]),
        word == ("w", "a", "x"),
        word[:2] == ("w", "a"),
    )


@pytest.mark.parametrize("prefix", [
    ("w", "a", "x"), ("w", "ab", "b", "a", "x1"), ("w", "a", "a", "a", "tail"),
    ("w", "b") + ("z",) * 64 + ("x",), ("w", "β", "ab", "xβ"), ("other", "w", "a"),
])
def test_l3_overlap_and_continuations(prefix):
    machine = ResidualAutomaton(SELECTORS)
    short = machine.contract_path(prefix)
    source = iter(prefix)
    assert all(component in source for component in short)
    assert len(short) < machine.state_count
    assert machine.residual(short) == machine.residual(prefix)
    assert machine.contract_path(short) == short
    if len(prefix) > 64:
        assert len(short) < len(prefix)
    alphabet = ("a", "ab", "abc", "b", "x", "x1", "xβ", "xx1", "β")
    for size in range(3):
        for tail in itertools.product(alphabet, repeat=size):
            expected = _reference(prefix + tail)
            assert _reference(short + tail) == expected
            assert machine.membership(prefix + tail) == machine.membership(short + tail) == expected


def test_l3_representative_bound():
    machine = ResidualAutomaton(SELECTORS)
    assert machine.d_sel == max(map(len, machine.representatives)) < machine.state_count
    for state, word in enumerate(machine.representatives):
        assert machine.residual(word) == state
        assert machine.membership(word) == _reference(word)
        for name in machine.alphabet:
            assert machine.membership(word + (name,)) == _reference(word + (name,))


@pytest.mark.parametrize("pattern", ["/w/**x", "/w/{a,}/**", "/w/{a,{b,c}/**"])
def test_l3_rejects_incomplete_segments(pattern):
    with pytest.raises(ValueError):
        Glob(pattern)


# Local data only. No driver is executed.
@pytest.mark.parametrize("change", [
    {"workspace_rel": "../w"},
    {"aux_roots": ("a/../b",)},
    {"check_paths": ("{ROOT}/../x",)},
    {"check_paths": ("{ROOT}-other/x",)},
    {"initial_entries": (InitialEntry("{WS}/../item", "file"),)},
    {"initial_entries": (InitialEntry("{WS}/link", "symlink", target="../x"),)},
    {"steps": (TraceStep("rename", "{WS}/item", dest="{ROOT}/../x"),)},
    {"steps": (TraceStep("symlink", "{WS}/link", target="../x"),)},
], ids=["workspace", "aux", "check", "sibling", "entry", "initial-link", "dest", "target"])
def test_fixture_path_validation(change):
    case = OracleCase("fixture", "layout", **change)
    with pytest.raises(ValueError, match="invalid relative root|invalid fixture path|outside fixture"):
        with materialize_case(case):
            pytest.fail("invalid case materialized")


def test_fixture_internal_link_and_cleanup():
    case = OracleCase("fixture", "layout", check_paths=("{WS}/link",), initial_entries=(
        InitialEntry("{WS}/link", "symlink", target="item"),
        InitialEntry("{WS}/item", "file", content="ok"),
    ))
    with materialize_case(case) as prepared:
        link, = prepared.check_paths
        assert link.is_symlink() and link.resolve() == prepared.workspace / "item"
        assert link.read_text() == "ok"
    assert not prepared.root.exists()


def test_latex_escaping_in_rendered_cells():
    raw = "_%&#{}$\\~^|<>–\r\nrow"
    expected = (r"\_\%\&\#\{\}\$\textbackslash{}\textasciitilde{}\textasciicircum{}"
                r"\textbar{}\textless{}\textgreater{}-- row")
    assert escape_latex(raw) == expected
    row = ParserBenchmarkRow(raw, "s_1", 1, 2, 3.0, 4.0, True, True)
    latex = render_latex(EvaluationReport(parsers=(row,)))
    assert expected + r" & s\_1 & 1 & 2 & 3.000 & Yes \\" in latex.splitlines()
    assert r"Throughput \& AST Fidelity" in latex


def _manifest_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        yield from value
        for child in value.values():
            yield from _manifest_strings(child)
    elif isinstance(value, list):
        for child in value:
            yield from _manifest_strings(child)


def _inspect_export(root, out, archive, expected, **options):
    manifest = export_artifact(root, out, tarball=archive, **options)
    assert manifest.passed and manifest.hygiene_findings == ()
    assert HygieneScanner().scan(out) == ()
    assert json.loads((out / "export-manifest.json").read_text()) == manifest.to_dict()
    inventory = {f.path: f for f in manifest.export_files}
    assert sorted(inventory) == sorted(expected)
    assert {str(p.relative_to(out)) for p in out.rglob("*") if p.is_file()} == (
        expected | {"export-manifest.json"}
    )
    forbidden = {"state.md", "claude.md", "notes", "runs", "targets", "__pycache__"}
    host_path = re.compile(r"(?i)(?:/(?:users|home|(?:private/)?var/folders)/|[a-z]:[\\/]users[\\/])")
    with tarfile.open(archive, "r:gz") as tar:
        assert tar.getnames() == sorted(expected)
        for member in tar:
            assert member.isfile() and member.mode == 0o644
            assert (member.uid, member.gid, member.mtime, member.uname, member.gname) == (0, 0, 0, "", "")
            name = PurePosixPath(member.name.casefold())
            assert not name.is_absolute() and ".." not in name.parts
            assert forbidden.isdisjoint(name.parts)
            assert not any(p.startswith(".git") for p in name.parts)
            data = tar.extractfile(member).read()
            entry = inventory[member.name]
            assert len(data) == entry.size_bytes and hashlib.sha256(data).hexdigest() == entry.sha256
            assert data == (out / member.name).read_bytes()
            assert not host_path.search(data.decode("utf-8")), member.name
            if member.name == "targets-manifest.json":
                strings = list(_manifest_strings(json.loads(data)))
                assert any(s.startswith("${LOCAL_PATH_") for s in strings)
                assert not any(re.match(r"^(?:/|~/|file://|[A-Za-z]:[\\/]|\\\\)", s) for s in strings)
            else:
                assert data == (root / member.name).read_bytes()
    return hashlib.sha256(archive.read_bytes()).hexdigest()


@pytest.mark.parametrize("scope", ["base", "working"])
def test_anonymous_export_and_archive_digest(tmp_path, scope):
    root = Path(__file__).resolve().parents[1]
    # Expand the declared allowlist independently of the exporter's walker.
    # Exact files may be absent from an older snapshot.
    expected = set()
    excluded = {".venv", ".pytest_cache", "__pycache__", ".ds_store", ".env", ".ssh",
                ".config", "credentials.json", "state.md", "claude.md", "notes",
                "targets", "runs"}
    for entry in DEFAULT_ALLOWLIST:
        base = root / entry.removesuffix("/**")
        candidates = base.rglob("*") if entry.endswith("/**") else (base,)
        for path in candidates:
            rel = path.relative_to(root).as_posix()
            parts = rel.casefold().split("/")
            if (any(p in excluded or p.startswith((".git", ".env.")) for p in parts)
                    or "/oracle/pocs/" in f"/{rel.casefold()}/"
                    or path.suffix.lower() in {".pyc", ".pyo"}):
                continue
            if not path.is_symlink() and path.is_file():
                expected.add(rel)
    assert {"pyproject.toml", "targets-manifest.json", "tests/test_adversarial_audit.py"} <= expected
    options = {}
    if scope == "base":
        # Also exercise an explicit subset that excludes this test module.
        expected.remove("tests/test_adversarial_audit.py")
        options["allowlist"] = tuple(sorted(expected))
    digests = [
        _inspect_export(root, tmp_path / tag, tmp_path / f"{scope}-{tag}.tar.gz",
                        expected, **options)
        for tag in ("first", "second")
    ]
    assert digests[0] == digests[1]
