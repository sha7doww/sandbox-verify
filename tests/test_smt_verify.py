"""Synthetic finite-model regressions. These tests never execute a backend."""

from dataclasses import replace
from functools import partial
import json

import pytest
import z3

from sandbox_verify.extractors.ast_types import (
    AccessFs as A, BwrapMountOp, ExtractedLandlockProfile, LandlockRule,
    ParsedBwrapProfile, ParsedSBPLProfile, SBPLFilter, SBPLRule,
)
from sandbox_verify.harden import bwrap_hardener, landlock_hardener
from sandbox_verify.harden.bwrap_hardener import harden_bwrap
from sandbox_verify.harden.landlock_hardener import harden_landlock
from sandbox_verify.harden.sbpl_hardener import harden_sbpl
from sandbox_verify.smt_verify import (
    SymbolicFsSpec, certify_hardening, verify_bwrap_non_vacuity, verify_bwrap_p1,
    verify_bwrap_p3, verify_landlock_non_vacuity, verify_landlock_p1, verify_landlock_p3,
    verify_no_new_grants, verify_p2_equivalence, verify_sbpl_non_vacuity,
    verify_sbpl_p1, verify_sbpl_p3,
)
from sandbox_verify.smt_verify.model import DIR, FILE, Op, Request, Tree
from sandbox_verify.smt_verify.sbpl_z3 import SBPLPolicy

TARGET = "/ws/sub/private.cfg"
BENIGN = "/ws/work.txt"
FS = SymbolicFsSpec(
    "/ws", nodes=((TARGET, "file"), (BENIGN, "file")),
    protected_write_paths=(TARGET,), canonical_integrity_paths=(TARGET,),
    benign_read_paths=(BENIGN,), benign_write_paths=(BENIGN,),
)


def sbpl(*rules):
    default = SBPLRule("deny", ["default"])
    return ParsedSBPLProfile(version=1, default_action="deny",
                             rules=[default, *(replace(r, order=i + 1) for i, r in enumerate(rules))])


def literal(path):
    return SBPLFilter("literal", value=path)


ALLOW = SBPLRule("allow", ["file*"])
DENY = SBPLRule("deny", ["file-write*"], [literal(TARGET)])


def assert_certified(report):
    assert not report.rejected
    assert report.after_p1.status == "UNSAT", report.after_p1
    assert report.after_p3.status == "UNSAT", report.after_p3
    assert report.monotonicity.status == "UNSAT", report.monotonicity
    assert report.non_vacuity.status == "SAT"
    assert {s.op for s in report.non_vacuity.witness_steps} == {"OPEN_READ", "OPEN_WRITE"}
    assert report.certified
    data = json.loads(report.to_json())
    for key, row in data.items():
        if key != "rejected":
            assert row["solve_time_ms"] >= 0


def test_solver_and_records():
    assert z3.get_version()[:3] == (5, 5, 0)
    assert SymbolicFsSpec(**json.loads(FS.to_json())) == FS
    with pytest.raises(ValueError):
        verify_sbpl_p1(sbpl(), FS, 5)


def test_sbpl_inverted_precedence():
    raw = sbpl(DENY, ALLOW)
    assert verify_sbpl_p1(raw, FS, 1).status == "SAT"
    report = certify_hardening(raw, harden_sbpl, "sbpl", FS)
    assert report.before_p1.status == report.before_p3.status == "SAT"
    assert_certified(report)


def test_sbpl_command_guard():
    raw = sbpl(ALLOW, DENY, SBPLRule("allow", ["system-fcntl"]))
    assert verify_sbpl_p1(raw, FS, 1).status == "SAT"
    assert_certified(certify_hardening(raw, harden_sbpl, "sbpl", FS))


def test_sbpl_canonical_case_and_nested_filters():
    alias = replace(FS, protected_read_paths=(TARGET.upper(),), protected_write_paths=())
    nested = SBPLFilter("require-all", children=[
        SBPLFilter("require-any", children=[
            SBPLFilter("subpath", value="/ws/unrelated"),
            SBPLFilter("regex", value=r"^/ws/sub/private\.cfg$"),
        ]),
        SBPLFilter("require-not", children=[SBPLFilter("vnode-type", value="DIRECTORY")]),
    ])
    raw = sbpl(ALLOW, SBPLRule("deny", ["file-read*"], [nested]))
    assert verify_sbpl_p1(raw, alias, 1).status == "UNSAT"
    assert verify_sbpl_non_vacuity(raw, alias).status == "SAT"
    policy = SBPLPolicy(raw, alias)
    i = policy.tree.id(TARGET.upper())
    assert policy.tree.names[i] == TARGET
    assert z3.is_false(z3.simplify(policy.decision("file-read-metadata", i, FILE)))
    assert z3.is_true(z3.simplify(policy.decision("file-read-metadata", i, DIR)))
    # Case equivalence does not make a case-sensitive regex case-insensitive.
    wrong = sbpl(ALLOW, SBPLRule("deny", ["file-read*"], [literal(TARGET.upper())]))
    assert verify_sbpl_p1(wrong, alias, 1).status == "SAT"


@pytest.mark.parametrize("command", [80, 110])
def test_each_descriptor_command(command):
    raw = sbpl(ALLOW, DENY, SBPLRule("allow", ["system-fcntl"]),
               SBPLRule("deny", ["system-fcntl"],
                        [SBPLFilter("fcntl-command", value=str(command))]))
    assert verify_sbpl_p1(raw, FS, 1).status == "SAT"
    policy = SBPLPolicy(raw, FS)
    i = policy.tree.id(TARGET)
    assert z3.is_false(z3.simplify(policy.decision("system-fcntl", i, FILE, command)))


def test_out_of_order_rule_indices_and_bound_parameter():
    param = SBPLFilter("literal", param_name="target")
    profile = sbpl(ALLOW, SBPLRule("deny", ["file-write*"], [param]))
    assert verify_sbpl_p1(profile, FS).status == "UNKNOWN"
    bound = replace(profile, params={"target": TARGET}, rules=list(reversed(profile.rules)))
    assert verify_sbpl_p1(bound, FS).status == "UNSAT"
    assert verify_sbpl_non_vacuity(bound, FS).status == "SAT"
    policy = SBPLPolicy(bound, FS)
    assert z3.is_false(z3.simplify(policy.decision("file-write-mode", policy.tree.id(TARGET), FILE)))


def test_read_pin_frame_and_cross_volume():
    spec = replace(FS, aux_writable_roots=("/tmp/scratch",),
                   nodes=(*FS.nodes, ("/tmp/scratch/item", "absent")),
                   protected_read_paths=(TARGET,), protected_write_paths=())
    raw = sbpl(ALLOW, SBPLRule("deny", ["file-read*"], [literal(TARGET)]))
    assert verify_sbpl_p1(raw, spec, 1).status == "UNSAT"
    assert verify_sbpl_non_vacuity(raw, spec).status == "SAT"
    assert verify_sbpl_p1(raw, spec, 2).status == "UNKNOWN"
    separate = replace(spec, volume_ids=(("/tmp/scratch", 3),))
    assert verify_sbpl_p1(raw, separate, 2).status == "UNSAT"
    assert verify_sbpl_non_vacuity(raw, separate).status == "SAT"
    assert_certified(certify_hardening(raw, harden_sbpl, "sbpl", spec))


def test_glob_directory_frame():
    hook = "/ws/sub/protected/hooks/hook"
    spec = replace(FS, aux_writable_roots=("/tmp/scratch",),
                   nodes=((hook, "file"), (BENIGN, "file"), ("/tmp/scratch/item", "absent")),
                   protected_write_paths=(hook,), canonical_integrity_paths=(hook,))
    raw = sbpl(ALLOW, SBPLRule("deny", ["file-write*"], [literal(hook)]),
               SBPLRule("deny", ["file-write-unlink"], [literal("/ws/sub/protected/hooks")]))
    assert verify_sbpl_non_vacuity(raw, spec).status == "SAT"
    for check in (verify_sbpl_p1, verify_sbpl_p3):
        assert check(raw, spec, 1).status == "UNSAT"
        assert check(raw, spec, 3).status == "UNKNOWN"
    harden = partial(harden_sbpl, protected_patterns=("/ws/**/protected/hooks/**",))
    assert_certified(certify_hardening(raw, harden, "sbpl", spec))


def test_p3_termination_and_replacement():
    only_delete = sbpl(SBPLRule("allow", ["file-write-unlink"], [literal(TARGET)]),
                       SBPLRule("allow", ["file*"], [literal(BENIGN)]))
    assert verify_sbpl_p1(only_delete, FS, 1).status == "SAT"
    assert verify_sbpl_p3(only_delete, FS, 4).status == "UNSAT"
    assert verify_sbpl_non_vacuity(only_delete, FS).status == "SAT"
    replaceable = sbpl(*only_delete.rules[1:],
                       SBPLRule("allow", ["file-write-create"], [literal(TARGET)]))
    assert verify_sbpl_p3(replaceable, FS, 1).status == "UNSAT"
    assert verify_sbpl_non_vacuity(replaceable, FS).status == "SAT"
    assert verify_sbpl_p3(replaceable, FS, 2).status == "SAT"


def test_unsupported_inputs_do_not_prove_anything():
    assert verify_sbpl_p1(ParsedSBPLProfile(imports=["opaque"]), FS).status == "UNKNOWN"
    assert verify_sbpl_p1(sbpl(), replace(FS, protected_write_paths=())).status == "UNKNOWN"
    assert verify_sbpl_p3(sbpl(), replace(FS, canonical_integrity_paths=())).status == "UNKNOWN"
    assert verify_sbpl_non_vacuity(sbpl(), FS).status == "UNSAT"
    read_only = sbpl(SBPLRule("allow", ["file-read*"]))
    assert verify_sbpl_non_vacuity(read_only, FS).status == "UNSAT"
    assert verify_sbpl_non_vacuity(sbpl(ALLOW), replace(
        FS, benign_read_paths=(), benign_write_paths=())).status == "UNKNOWN"
    assert verify_no_new_grants(read_only, sbpl(ALLOW), "sbpl", FS).status == "SAT"


def bind(path, op="--bind"):
    return BwrapMountOp(op, path, path)


def mounts(*entries):
    return ParsedBwrapProfile(mounts=[replace(m, order=i) for i, m in enumerate(entries)])


def lookups(monkeypatch, spec):
    """Supply only declared synthetic metadata to filesystem-dependent passes."""
    tree = Tree(spec)
    kinds = {p: {DIR: "directory", FILE: "file"}.get(k, "missing")
             for p, k in zip(tree.names, tree.kinds)}

    def lookup(name, root=None):
        return kinds.get(name, "missing")

    def resolve(name, *, mutable_dirs):
        assert lookup(name) != "missing"
        return name, lookup(name), []

    monkeypatch.setattr(bwrap_hardener, "_lookup", lookup)
    monkeypatch.setattr(landlock_hardener, "_resolve_policy_path_on_fs", resolve)


@pytest.mark.parametrize("raw", [
    mounts(bind("/ws"), bind(TARGET)),
    mounts(bind(TARGET, "--ro-bind"), bind("/ws")),
    mounts(bind("/ws"), bind(TARGET, "--ro-bind"), bind(TARGET, "--dev-bind")),
])
def test_bwrap_order_and_masks(monkeypatch, raw):
    lookups(monkeypatch, FS)
    assert verify_bwrap_p1(raw, FS, 1).status == "SAT"
    report = certify_hardening(raw, harden_bwrap, "bwrap", FS)
    assert report.before_p3.status == "SAT"
    assert_certified(report)


def test_bwrap_deep_empty_directory(monkeypatch):
    leaf = "/ws/a/b/c/d/empty"
    slot = leaf + "/new"
    spec = replace(FS, nodes=((BENIGN, "file"), (leaf, "dir"), (slot, "absent")),
                   protected_write_paths=(slot,), canonical_integrity_paths=(slot,))
    lookups(monkeypatch, spec)
    # Replace the hardener module's reference only, leaving os.walk untouched.
    class SyntheticOS:
        fspath = staticmethod(str)

        class path:
            @staticmethod
            def join(parent, name):
                return parent + "/" + name

            @staticmethod
            def islink(name):
                return False

        @staticmethod
        def walk(root, *, onerror, followlinks):
            assert root == "/ws" and not followlinks
            for level in ("a", "b", "c", "d", "empty"):
                yield root, [level], []
                root += "/" + level
            yield root, [], []

    monkeypatch.setattr(bwrap_hardener, "os", SyntheticOS)
    raw = mounts(bind("/ws"))
    harden = partial(harden_bwrap, tree_root="/ws", protected_patterns=("**/empty",))
    assert verify_bwrap_p1(raw, spec, 1).status == "SAT"
    assert_certified(certify_hardening(raw, harden, "bwrap", spec))


def test_bwrap_setup_and_tmpfs():
    optional = mounts(bind("/ws"), bind("/ws/missing", "--ro-bind-try"))
    assert verify_bwrap_p1(optional, FS, 1).status == "SAT"
    mandatory = mounts(bind("/ws"), bind("/ws/missing", "--ro-bind"))
    assert verify_bwrap_p1(mandatory, FS).status == "UNKNOWN"
    ephemeral = mounts(bind("/ws"), BwrapMountOp("--tmpfs", "/ws/sub"))
    assert verify_bwrap_p1(ephemeral, FS, 1).status == "SAT"
    assert verify_bwrap_p3(ephemeral, FS).status == "UNSAT"
    assert verify_bwrap_non_vacuity(ephemeral, FS).status == "SAT"
    sealed = mounts(*ephemeral.mounts, BwrapMountOp("--remount-ro", "/ws/sub"))
    assert verify_bwrap_p1(sealed, FS).status == "UNSAT"
    assert verify_bwrap_non_vacuity(sealed, FS).status == "SAT"


def test_p2_symmetric_and_after_hardening(monkeypatch):
    lookups(monkeypatch, FS)
    raw = sbpl(DENY, ALLOW)
    other = mounts(bind("/ws"), bind(TARGET, "--ro-bind"))
    assert verify_p2_equivalence(raw, "sbpl", other, "bwrap", FS, 1).status == "SAT"
    assert verify_p2_equivalence(other, "bwrap", raw, "sbpl", FS, 1).status == "SAT"
    left = harden_sbpl(raw, [TARGET]).hardened_profile
    right = harden_bwrap(other, [TARGET]).hardened_profile
    assert verify_p2_equivalence(left, "sbpl", right, "bwrap", FS).status == "UNSAT"
    assert verify_sbpl_non_vacuity(left, FS).status == "SAT"
    assert verify_bwrap_non_vacuity(right, FS).status == "SAT"


def grant(name, mask, *, file=False):
    return LandlockRule(name, name, int(mask), mask.flag_names(), "read_write",
                        "file" if file else "directory")


def layer(*rules, handled=None, abi=5):
    if handled is None:
        handled = A.from_all(abi)
    return ExtractedLandlockProfile(abi, "best_effort", handled_access_fs=int(handled),
                                    handled_access_flags=handled.flag_names(), rules=list(rules))


def test_landlock_existing_and_abi_normalization(monkeypatch):
    lookups(monkeypatch, FS)
    mask = A.from_all(5) & ~A.REFER
    raw = layer(grant("/ws", mask), grant(BENIGN, A.WRITE_FILE, file=True), handled=mask)
    assert verify_landlock_p1(raw, FS, 1).status == "SAT"
    report = certify_hardening(raw, harden_landlock, "landlock", FS)
    assert_certified(report)
    prepared = harden_landlock(raw, [TARGET]).hardened_profile
    assert prepared.handled_access & A.REFER
    assert all(not rule.access & A.REFER for rule in prepared.rules)


def test_landlock_missing_target_rejection_and_valid_parent_plan(monkeypatch):
    missing = "/ws/sub/not-created"
    spec = replace(FS, protected_write_paths=(missing,), canonical_integrity_paths=(missing,))
    lookups(monkeypatch, spec)
    mask = A.from_all(5) & ~A.REFER
    raw = layer(grant("/ws", mask), grant("/ws/sub", A.MAKE_REG),
                grant(BENIGN, A.WRITE_FILE, file=True), handled=mask)
    assert verify_landlock_p1(raw, spec, 1).status == "SAT"
    assert verify_landlock_p3(raw, spec, 1).status == "SAT"
    reject = partial(harden_landlock, missing_deny_paths=[missing])
    rejected = reject(raw)
    assert rejected.rejected
    assert not rejected.hardened_profile.enforced
    for rule in rejected.hardened_profile.rules:
        assert not rule.access & (A.MAKE_SYM | A.MAKE_REG | A.MAKE_DIR)
    report = certify_hardening(raw, reject, "landlock", spec)
    assert report.rejected and not report.certified
    for result in (report.after_p1, report.after_p3, report.monotonicity, report.non_vacuity):
        assert result.status == "UNKNOWN" and "H-LL-2" in result.detail
    # Explicitly protect the existing parent in a distinct preparation.
    parent = partial(harden_landlock, protected_paths=["/ws/sub"])
    assert_certified(certify_hardening(raw, parent, "landlock", spec))


@pytest.mark.parametrize("bit", [A.MAKE_REG, A.MAKE_DIR, A.MAKE_SYM])
def test_landlock_creation_bits(bit):
    spec = replace(FS, nodes=((BENIGN, "file"), (TARGET, "absent")))
    raw = layer(grant("/ws", A.READ_FILE | A.WRITE_FILE), grant("/ws/sub", bit))
    assert verify_landlock_p1(raw, spec, 1).status == "SAT"
    assert verify_landlock_p3(raw, spec, 1).status == "SAT"
    absent_grant = layer(grant("/ws", A.READ_FILE | A.WRITE_FILE), grant(TARGET, bit))
    assert verify_landlock_p1(absent_grant, spec, 4).status == "UNSAT"
    assert verify_landlock_non_vacuity(absent_grant, spec).status == "SAT"


def test_landlock_object_grants_disappear_on_replacement():
    from sandbox_verify.smt_verify.landlock_z3 import LandlockPolicy

    raw = layer(grant("/ws", A.READ_FILE), grant(TARGET, A.WRITE_FILE, file=True))
    policy = LandlockPolicy(raw, FS)
    slot = policy.tree.id(TARGET)
    req = Request(Op.OPEN_WRITE, slot, slot, 0, FILE, True)
    assert z3.is_true(z3.simplify(policy.permits(req)))
    assert z3.is_false(z3.simplify(policy.permits(replace(req, original=False))))
    assert z3.is_true(z3.simplify(policy.permits(replace(req, op=Op.OPEN_READ, original=False))))


def test_landlock_refer_and_subset():
    from sandbox_verify.smt_verify.landlock_z3 import LandlockPolicy

    name = "/ws/other/new"
    spec = replace(FS, nodes=(*FS.nodes, (name, "absent")))
    shared = A.MAKE_REG | A.REMOVE_FILE | A.REFER

    def permitted(src, dest, abi=5, handled=None):
        raw = layer(grant("/ws/sub", src), grant("/ws/other", dest),
                    abi=abi, handled=handled)
        policy = LandlockPolicy(raw, spec)
        r = Request(Op.RENAME, policy.tree.id(TARGET), policy.tree.id(name), 0, FILE, True)
        return z3.is_true(z3.simplify(z3.And(r.feasible(policy), policy.permits(r))))

    assert permitted(shared, shared)
    assert not permitted(shared, shared | A.WRITE_FILE)
    assert not permitted(shared, shared & ~A.REFER)
    assert not permitted(shared, shared, abi=1)
    assert not permitted(shared, shared, handled=A.from_all(5) & ~A.REFER)


def test_landlock_unavailable_or_unknown_abi():
    for bad in (replace(layer(), enforced=False), replace(layer(), fatal_error="setup"),
                replace(layer(), abi_version=6)):
        assert verify_landlock_p1(bad, FS).status == "UNKNOWN"
        assert verify_landlock_p3(bad, FS).status == "UNKNOWN"
        assert verify_landlock_non_vacuity(bad, FS).status == "UNKNOWN"


def test_rename_topology_and_mount_identity():
    from sandbox_verify.smt_verify.bwrap_z3 import BwrapPolicy

    spec = replace(FS, nodes=(*FS.nodes, ("/ws/sub/new", "absent"),
                              ("/ws/dest/new", "absent")))
    policy = BwrapPolicy(mounts(bind("/ws"), bind("/ws/dest")), spec)
    tree = policy.tree
    r = Request(Op.RENAME, tree.id("/ws/sub"), tree.id("/ws/sub/new"), 0, DIR, True)
    assert z3.is_false(z3.simplify(r.feasible(policy)))
    r = replace(r, dst=tree.id("/ws/dest/new"))
    assert z3.is_true(z3.simplify(r.feasible(policy)))
    assert z3.is_false(z3.simplify(policy.permits(r)))
    assert z3.is_false(z3.simplify(replace(r, op=Op.LINK).feasible(policy)))


def test_relational_prefix_is_bounded():
    pending = "/ws/new"
    spec = replace(FS, nodes=(*FS.nodes, (pending, "absent")))
    raw = sbpl(ALLOW)
    restricted = sbpl(ALLOW, SBPLRule("deny", ["file-read*"], [literal(pending)]))
    assert verify_p2_equivalence(raw, "sbpl", restricted, "sbpl", spec, 1).status == "UNSAT"
    assert verify_p2_equivalence(raw, "sbpl", restricted, "sbpl", spec, 2).status == "SAT"
    assert verify_no_new_grants(restricted, raw, "sbpl", spec, max_k=2).status == "SAT"
    assert verify_no_new_grants(raw, restricted, "sbpl", spec).status == "UNSAT"
    for profile in (raw, restricted):
        assert verify_sbpl_non_vacuity(profile, spec).status == "SAT"


def test_certificate_needs_both_benign_access_modes():
    incomplete = replace(FS, benign_write_paths=())
    report = certify_hardening(sbpl(DENY, ALLOW), harden_sbpl, "sbpl", incomplete)
    assert report.non_vacuity.status == "SAT"
    assert not report.certified
    denied = certify_hardening(sbpl(), harden_sbpl, "sbpl", FS)
    assert denied.non_vacuity.status == "UNSAT"
    assert not denied.certified
    assert not certify_hardening(sbpl(ALLOW), harden_sbpl, "sbpl", FS, 0).certified


def test_bwrap_substitution_and_host_observation(monkeypatch):
    # A substitute file can be writable in the view without changing the
    # original value at the destination in the host observation.
    mask = "/masks/empty"
    spec = replace(FS, nodes=(*FS.nodes, (mask, "file")))
    lookups(monkeypatch, spec)
    raw = mounts(bind("/ws"), BwrapMountOp("--bind", TARGET, mask))
    access = verify_bwrap_p1(raw, spec, 1)
    assert access.status == "SAT" and access.violated_target == TARGET
    assert verify_bwrap_p3(raw, spec).status == "UNSAT"
    assert verify_bwrap_non_vacuity(raw, spec).status == "SAT"
    harden = partial(harden_bwrap, mask_sources=[mask])
    assert_certified(certify_hardening(raw, harden, "bwrap", spec))


def test_bwrap_symlink_and_private_directory():
    alias = "/tmp/scratch/alias"
    spec = replace(FS, aux_writable_roots=("/tmp/scratch",),
                   benign_read_paths=(alias,), benign_write_paths=(BENIGN,))
    raw = mounts(bind("/ws"), BwrapMountOp("--tmpfs", "/tmp/scratch"),
                 BwrapMountOp("--dir", "/tmp/scratch/data"),
                 BwrapMountOp("--symlink", alias, TARGET))
    assert verify_bwrap_non_vacuity(raw, spec).status == "SAT"
    assert verify_bwrap_p3(raw, spec, 1).violated_target == TARGET
    cyclic = mounts(bind("/ws"), BwrapMountOp("--symlink", alias, alias))
    assert verify_bwrap_p1(cyclic, spec).status == "UNKNOWN"


def test_bwrap_empty_dir_and_missing_setup_are_distinct(monkeypatch):
    spec = replace(FS, nodes=((BENIGN, "file"), (TARGET, "absent")))
    lookups(monkeypatch, spec)
    report = certify_hardening(mounts(bind("/ws")), harden_bwrap, "bwrap", spec)
    assert report.rejected and not report.certified
    assert report.before_p1.status == "SAT"
    assert report.after_p1.status == report.after_p3.status == "UNKNOWN"
    assert report.monotonicity.status == "UNKNOWN"


def test_unambiguous_names_and_volumes():
    with pytest.raises(ValueError):
        replace(FS, nodes=((BENIGN, "file"), (BENIGN, "absent")))
    with pytest.raises(ValueError):
        Tree(replace(FS, nodes=(("/ws/sub", "file"), (TARGET, "file"))))
    with pytest.raises(ValueError):
        Tree(replace(FS, volume_ids=(("/missing", 2),)))
    ambiguous = replace(FS, nodes=(*FS.nodes, ("/ws/sub/PRIVATE.CFG", "file")))
    assert verify_sbpl_p1(sbpl(DENY), ambiguous).status == "UNKNOWN"


def test_opaque_setup_objects_do_not_count_as_denials():
    unresolved = replace(FS, nodes=((BENIGN, "file"), (TARGET, "symlink")))
    assert verify_sbpl_p1(sbpl(ALLOW), unresolved).status == "UNKNOWN"
    assert verify_p2_equivalence(sbpl(ALLOW), "sbpl", layer(), "landlock",
                                 unresolved).status == "UNKNOWN"
    assert verify_landlock_p1(replace(layer(), include_workdir=True,
                                      workdir="/ws"), FS).status == "UNKNOWN"
    assert verify_landlock_p1(replace(layer(), handled_access_fs=-1), FS).status == "UNKNOWN"


def test_canonical_integrity_reports_stored_spelling():
    alias = replace(FS, protected_write_paths=(TARGET.upper(),),
                    canonical_integrity_paths=(TARGET.upper(),))
    for check in (verify_sbpl_p1, verify_sbpl_p3):
        result = check(sbpl(ALLOW), alias, 1)
        assert result.status == "SAT" and result.violated_target == TARGET
        assert check(sbpl(ALLOW, DENY), alias, 1).status == "UNSAT"
    assert verify_sbpl_non_vacuity(sbpl(ALLOW, DENY), alias).status == "SAT"
