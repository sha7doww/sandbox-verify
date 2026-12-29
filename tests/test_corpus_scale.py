"""Synthetic model measurements and materialization only. No backend execution."""

from __future__ import annotations

import csv
import json
from collections import Counter
from dataclasses import replace
from pathlib import Path
from time import perf_counter

import pytest
import z3

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.completeness import residuals as r
from sandbox_verify.completeness.eligibility import (
    MODELED_OPERATIONS, classify_small_scope_eligibility, summarize_eligibility,
)
from sandbox_verify.corpus.cli import main
from sandbox_verify.corpus.generator import ARCHETYPES, BACKENDS, generate_workspaces
from sandbox_verify.corpus.linux_bundle import BUNDLE_NAME, build_linux_stage2_bundle
from sandbox_verify.corpus.runner import _stress_profiles, _sweep, run_corpus
from sandbox_verify.extractors.ast_types import (
    ExtractedLandlockProfile, ParsedBwrapProfile, ParsedSBPLProfile,
)
from sandbox_verify.ir import (
    BwrapProfile, LandlockProfile, PolicySpec, SBPLProfile, SBPLRule, UnifiedSandboxIR,
)
from sandbox_verify.oracle.live_executor import execute_batch, summarize_results
from sandbox_verify.oracle.schema import OracleCase
from sandbox_verify.verifier import BoundedModelChecker, NodeSpec, Op, WorldSpec


@pytest.mark.parametrize("prop", ["P1", "P2", "P3"])
def test_exact_residual_machine(prop):
    policy = PolicySpec(
        name="choices", extra_writable_roots=("/cache",),
        read_allow=("literal:/ws/ok",), read_deny=("subpath:/ws/internal",),
        write_allow=("/ws/build/*",), write_deny=("/ws/**/{a,b}/x?",),
        protected_canonical_paths=("/ws/a/x1",), nonexistent_targets=("/ws/b/x2",),
    )
    report = classify_small_scope_eligibility(policy, property_name=prop)
    expected = r.ResidualAutomaton([
        r.Glob("/**"), r.Literal("/ws/ok"), r.Subpath("/ws/internal"),
        r.Glob("/ws/build/*"), r.Glob("/ws/**/{a,b}/x?"),
        r.Subpath("/ws"), r.Subpath("/cache"), r.Literal("/ws/a/x1"), r.Literal("/ws/b/x2"),
    ])
    assert report.eligible_k4 and not report.disqualifying_reasons
    assert report.d_sel == expected.d_sel
    assert report.residual_states == expected.state_count
    assert report.depth_bound == expected.d_sel + 2
    assert [c.code for c in report.checks] == ["H1", "H2", "H3", "H4", "H5"]
    assert json.loads(json.dumps(report.to_dict()))["checks"] == [c.to_dict() for c in report.checks]


@pytest.mark.parametrize(("code", "kwargs"), [
    ("H1", {"existential_snapshot": False}), ("H1", {"reachability_closed": False}),
    ("H2", {"dynamic_predicates": True}), ("H2", {"quotient_closed": False}),
    ("H3", {"contraction_closed": False}), ("H3", {"acyclic": False}),
    ("H3", {"finite_writable_roots": False}), ("H3", {"finite_mount_anchors": False}),
    ("H3", {"symlink_bound": None}), ("H3", {"symlink_bound": -1}),
    ("H4", {"plan_local": False}), ("H4", {"single_target": False}),
    ("H4", {"property_name": "P4"}), ("H5", {"depth_only_budgets": False}),
    *(("H5", {"operations": (*MODELED_OPERATIONS, op)})
      for op in ("network", "ioctl", "host_mutation", "mount")),
])
def test_independent_disqualifications(code, kwargs):
    report = classify_small_scope_eligibility(PolicySpec(write_deny=("/**/leaf",)), **kwargs)
    assert not report.eligible_k4 and report.depth_bound is None
    assert len(report.checks) == 5
    assert [c.code for c in report.checks if not c.satisfied] == [code]
    assert len(report.disqualifying_reasons) == 1
    assert report.disqualifying_reasons[0].startswith(code)


@pytest.mark.parametrize("pattern", [
    r"regex:^/(.*)/\1$", r"/ws/(.*)/\1", "dynamic:cwd", "/ws/a**b", "/bad/{x}",
])
def test_unsupported_selector_preserves_other_diagnostics(pattern):
    report = classify_small_scope_eligibility(
        PolicySpec(write_deny=(pattern,)), existential_snapshot=False, operations=("network",))
    assert report.d_sel is report.residual_states is report.depth_bound is None
    assert [c.code for c in report.checks if not c.satisfied] == ["H1", "H2", "H5"]
    assert not report.eligible_k4


def test_corpus_distribution_and_contract():
    workspaces = generate_workspaces()
    assert len(workspaces) == 200
    assert workspaces == generate_workspaces(200, seed=2027)
    assert workspaces[:8] != generate_workspaces(8, seed=2028)
    assert workspaces[:12] == generate_workspaces(12)
    assert Counter(w.archetype for w in workspaces) == dict.fromkeys(ARCHETYPES, 25)
    assert len({w.policy.name for w in workspaces}) == 200
    for ws in workspaces:
        assert isinstance(ws.policy, PolicySpec)
        assert isinstance(ws.parsed_sbpl, ParsedSBPLProfile)
        assert isinstance(ws.parsed_bwrap, ParsedBwrapProfile)
        assert isinstance(ws.extracted_landlock, ExtractedLandlockProfile)
        assert tuple(type(ir.profile) for ir in ws.profiles()) == (
            SBPLProfile, BwrapProfile, LandlockProfile)
        assert all(ws.policy.write_denied(p) for p in ws.policy.protected_canonical_paths)
        names = {"/" + e.path for e in ws.entries}
        assert not names.intersection(ws.policy.nonexistent_targets)
        assert {m.source for m in ws.bwrap.mounts} <= names
        assert {g.path for g in ws.landlock.rules} <= names
    hooks = "ws/sub/protected/hooks"
    assert any(e.kind == "dir" and e.path == hooks for e in workspaces[1].entries)
    assert not any(e.path.startswith(hooks + "/") for e in workspaces[1].entries)
    assert any(e.kind == "symlink" and not Path(e.target).is_absolute()
               for e in workspaces[5].entries)
    assert {dict(ws.volumes)["/tmp/build_cache"] for ws in workspaces[4::8]} == {0, 1}
    assert Counter(w.marker for w in workspaces) == {
        None: 185, "fixed_pristine_snapshot": 8, "unmodeled_ioctl": 7,
    }
    reports = [ws.eligibility() for ws in workspaces]
    assert all(r.eligible_k4 == (ws.marker is None) for ws, r in zip(workspaces, reports))
    summary = summarize_eligibility(iter(reports))
    assert summary["total"] == 200 and summary["eligible"] == 185
    assert summary["eligible_percent"] == 92.5
    assert summary["pass_rates"] == {"H1": .96, "H2": 1, "H3": 1, "H4": 1, "H5": .965}
    assert summarize_eligibility([])["eligible_percent"] is None


def test_projected_p3_is_stateful():
    # There is no direct write grant. Replacement requires two transitions.
    policy = PolicySpec(protected_canonical_paths=("/ws/file",))
    ir = UnifiedSandboxIR("replace", "sbpl", policy=policy, sbpl=SBPLProfile((
        SBPLRule("allow", "file-write-unlink"), SBPLRule("allow", "file-write-create"),
    )))

    def verdicts(profile):
        row = _sweep(profile, policy.protected_canonical_paths, 3)
        return [x["verdict"] for x in row["checks"]]

    assert verdicts(ir) == ["unsat", "sat", "sat"]
    missing = replace(policy, nonexistent_targets=policy.protected_canonical_paths)
    assert verdicts(replace(ir, policy=missing)) == ["sat"] * 3
    assert verdicts(replace(ir, sbpl=SBPLProfile())) == ["unsat"] * 3


def test_projection_against_backend_bmc():
    # Compare to a concrete-world unrolling with the same operation domain.
    for ir in _stress_profiles(2):
        paths = ir.policy.protected_canonical_paths
        path, = paths
        dirs = ("/ws", "/ws/packages", "/ws/packages/pkg_0000")
        world = WorldSpec("reference", (*(NodeSpec(p, "dir") for p in dirs), NodeSpec(path)))
        checker = BoundedModelChecker(world, ir.policy, ir)
        solver, fs, steps, _ = checker.build(2)
        solver.add(checker.canonical_closure_breach(fs, 2))
        for step in steps:
            solver.add(step.arg1 == fs.paths.idx(path),
                       z3.Or([step.op == op for op in (Op.NOOP, Op.OPEN_WRITE,
                                                       Op.UNLINK, Op.CREATE_FILE)]))
        reference = str(solver.check())
        assert reference in {"sat", "unsat"}
        assert _sweep(ir, paths, 2)["checks"][-1]["verdict"] == reference


def test_stress_sizes_and_limits():
    for count in (1, 25, 100, 250, 500):
        sbpl, bwrap, landlock = _stress_profiles(count)
        assert len(sbpl.sbpl.rules) == len(bwrap.bwrap.mounts) == len(landlock.landlock.rules) == count
    with pytest.raises(ValueError):
        run_corpus(workers=0)
    with pytest.raises(ValueError):
        generate_workspaces(-1)


@pytest.fixture(scope="module")
def exported(tmp_path_factory):
    output = tmp_path_factory.mktemp("quick")
    start = perf_counter()
    assert main(["--quick", "--workspaces", "12", "--max-rules", "50",
                 "--workers", "1", "--seed", "2027", "--emit-linux-bundle",
                 "--out-dir", str(output)]) == 0
    assert perf_counter() - start < 10
    return output


def test_quick_exports(exported):
    assert {f.name for f in exported.iterdir()} == {
        "corpus-report.json", "corpus-workspaces.csv", "corpus-eligibility.csv",
        "corpus-stress-rules.csv", "corpus-tables.md", "corpus-tables.tex", BUNDLE_NAME,
    }
    assert HygieneScanner(extra_host_prefixes=[str(exported)]).scan(exported) == ()
    report = json.loads((exported / "corpus-report.json").read_text())
    assert report["config"]["z3"] == z3.get_version_string()
    assert report["config"]["rules"] == [10, 25, 50]
    assert report["corpus_bmc"]["queries"] == 12 * 3 * 4
    assert report["stress_bmc"]["queries"] == 3 * 3 * 5
    assert report["end_to_end_queries_per_second"] > 0
    for key in ("corpus_bmc", "stress_bmc"):
        assert set(report[key]["latency_ms"]) == {"min", "p50", "p90", "p95", "p99", "max"}
        assert report[key]["verdicts"].keys() == {"sat", "unsat"}
    assert set(report["eligibility"]["d_sel"]) == {"min", "p50", "p90", "p95", "max"}
    for backend in BACKENDS:
        hardening = report["by_backend"][backend]["hardening"]
        assert hardening["plans"] == 12
        assert hardening["rejected"] == int(backend != "sbpl")
        assert hardening["idempotence_rate"] == 1
        assert 0 <= hardening["false_block_rate"] <= 1
        assert hardening["protected_block_rate"] == 1
        assert hardening["rule_overhead_ratio"] is not None
    for name, expected in (("workspaces", 36), ("stress-rules", 45), ("eligibility", 12)):
        with (exported / f"corpus-{name}.csv").open(newline="") as stream:
            rows = list(csv.DictReader(stream))
        assert len(rows) == expected and all(None not in row for row in rows)
    assert "| Policies |" in (exported / "corpus-tables.md").read_text()
    tex = (exported / "corpus-tables.tex").read_text()
    assert tex.count(r"\toprule") == tex.count(r"\midrule") == tex.count(r"\bottomrule") == 5


def test_worker_independent_verdicts_and_counts(exported):
    sequential = json.loads((exported / "corpus-report.json").read_text())
    parallel = run_corpus(workers=2)

    def stable(rows):
        return [({k: v for k, v in row.items() if k not in ("checks", "prepare_ms")},
                 [(c["k"], c["verdict"]) for c in row["checks"]]) for row in rows]

    assert sequential["eligibility"] == parallel["eligibility"]
    for key in ("workspaces", "stress"):
        assert stable(sequential[key]) == stable(parallel[key])
    for key in BACKENDS:
        assert sequential["by_backend"][key]["hardening"] == parallel["by_backend"][key]["hardening"]


def test_all_linux_inputs_are_declared_and_materialized(exported):
    data = json.loads((exported / BUNDLE_NAME).read_text())
    cases = [OracleCase.from_dict(record) for record in data]
    assert [c.to_dict() for c in cases] == data
    assert cases == build_linux_stage2_bundle()
    assert len({c.case_id for c in cases}) == len(cases) == 64
    assert Counter(c.backend_spec.backend for c in cases) == {"bwrap": 32, "landlock": 32}
    for before, after in zip(cases[::2], cases[1::2]):
        assert before.case_id.endswith("_before")
        assert before.case_id.removesuffix("_before") + "_after" == after.case_id
        assert before.steps == after.steps and before.initial_entries == after.initial_entries
        assert before.backend_spec != after.backend_spec

    def forbidden(*args, **kwargs):
        pytest.fail("dry-run tried to execute an external command")

    results = execute_batch(cases, mode="dry_run", subprocess_runner=forbidden)
    summary = summarize_results(results)
    assert summary["paired_count"] == 32
    assert summary["dry_run_count"] == 64 and summary["executed_count"] == 0
    abis = set()
    omitted = []
    for case, result in zip(cases, results, strict=True):
        assert result.mode == "dry_run" and result.exit_code is None
        assert result.before_snapshot == result.after_snapshot
        snapshot = result.before_snapshot
        entries = {e.path: e.kind for e in case.initial_entries}
        assert all(snapshot[path]["kind"] == kind for path, kind in entries.items())
        spec = case.backend_spec
        if spec.backend == "bwrap":
            args = spec.bwrap_argv
            assert args[:3] == ["--ro-bind", "/", "/"]
            assert len(args) % 3 == 0
            paths = []
            for i in range(3, len(args), 3):
                op, src, dest = args[i:i + 3]
                assert op in {"--bind", "--ro-bind", "--dev-bind"}
                paths.extend([src, dest])
        else:
            config = spec.landlock_config
            abis.add(config["abi"])
            if config.get("ruleset_omitted"):
                omitted.append(case.case_id)
            paths = [rule["path"] for rule in config["rules"]]
        for path in paths:
            assert path.startswith("{ROOT}/")
            rel = path.removeprefix("{ROOT}/")
            assert rel in entries and rel in snapshot
        for step in case.steps:
            if step.op == "create_file":
                assert step.path not in snapshot
                assert snapshot[str(Path(step.path).parent)]["kind"] == "dir"
            else:
                assert step.path in snapshot
            if step.dest:
                assert step.dest not in snapshot
                assert snapshot[str(Path(step.dest).parent)]["kind"] == "dir"
    assert abis == {1, 2, 3, 4, 5}
    assert omitted == ["landlock_empty_before"]
