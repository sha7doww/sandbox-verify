"""RQ4 regression checks. No real sandbox or filesystem policy is applied."""

import csv
from dataclasses import replace
from itertools import permutations, product
import json
import math
import platform
import re
from statistics import median

import pytest
import z3

from sandbox_verify.completeness.residuals import Glob, ResidualAutomaton, contract_path
from sandbox_verify.scale import ScaleReport, bench, cli
from sandbox_verify.scale.plots_data import render_latex, render_markdown, write_artifacts
from sandbox_verify.verifier import Op, check_access_reachable

BACKENDS = ("sbpl", "bwrap", "landlock")
VARIANTS = ("raw", "hardened")
PROPERTIES = ("P1", "P2", "P3")
CSV_FILES = {
    "scale-s1-k.csv": ("s1", "backend profile k status solve_ms plain_status plain_ms speedup "
                      "decisions conflicts propagations plain_decisions plain_conflicts "
                      "plain_propagations"),
    "scale-s2-rules.csv": ("s2", "backend rules k status bmc_ms solve_ms harden_ms dfa_ms "
                          "residual_count d_sel"),
    "scale-s3-contraction.csv": ("s3", "backend profile k depth contracted_depth d_sel nodes "
                                "contracted_nodes node_reduction status contracted_status "
                                "solve_ms contracted_ms speedup"),
    "scale-s4-summary.csv": ("s4", "property backend n min_ms p50_ms p90_ms max_ms"),
}
FILES = {*CSV_FILES, "scale-report.json", "scale-tables.md", "scale-tables.tex"}


@pytest.fixture(scope="module")
def report():
    return bench.run_suite()


@pytest.fixture(scope="module")
def exports(report, tmp_path_factory):
    root = tmp_path_factory.mktemp("exports")
    write_artifacts(report, root)
    return root


def positive(*values):
    assert all(math.isfinite(v) and v > 0 for v in values)


def test_s1_exact_bounds_and_paired_trials(report):
    matrix = set(product(BACKENDS, VARIANTS, range(1, 5)))
    assert len(report.s1) == len(matrix)
    assert {(r.backend, r.profile, r.k) for r in report.s1} == matrix
    for r in report.s1:
        assert r.status == r.plain_status == ("sat" if r.profile == "raw" else "unsat")
        positive(r.solve_ms, r.plain_ms, r.speedup)
        assert r.speedup == r.plain_ms / r.solve_ms
        for trials, ms, prefix in ((r.default_trials, r.solve_ms, ""),
                                   (r.plain_trials, r.plain_ms, "plain_")):
            assert len(trials) == 3
            assert {t["status"] for t in trials} == {r.status}
            positive(*(t["ms"] for t in trials))
            assert median(t["ms"] for t in trials) == ms
            counters = ("decisions", "conflicts", "propagations")
            observed = [getattr(r, prefix + c) for c in counters]
            assert any([t[c] for c in counters] == observed for t in trials if t["ms"] == ms)
            assert all(v is None or isinstance(v, int) and v >= 0 for v in observed)
    assert any(r.decisions and r.propagations for r in report.s1)


def test_s1_same_assertions_and_fresh_solvers(monkeypatch):
    observed = []
    check = bench._check

    def capture(solver, expected):
        observed.append((solver, solver.sexpr()))
        return check(solver, expected)

    monkeypatch.setattr(bench, "_check", capture)
    monkeypatch.setattr(bench, "BOUNDS", (1,))
    monkeypatch.setattr(bench, "BACKENDS", ("sbpl",))
    rows = bench.run_s1(quick=True)
    assert len(observed) == 2 * len(rows) == 4
    for (default, a), (plain, b) in zip(observed[::2], observed[1::2]):
        assert default is not plain
        assert a == b and "op_0" in a


@pytest.mark.parametrize("backend", BACKENDS)
def test_hardened_world_retains_read_and_control_write(backend):
    paths, world, policy = bench._flat(2)
    lookup = bench.ll._resolve_policy_path_on_fs
    profiles = bench._profiles(backend, bench._input(backend, paths), paths[0])
    assert bench.ll._resolve_policy_path_on_fs is lookup
    for name, op, expected in ((paths[0], Op.OPEN_READ, "sat"),
                               (paths[0], Op.OPEN_WRITE, "unsat"),
                               (paths[1], Op.OPEN_WRITE, "sat")):
        result = check_access_reachable(policy, profiles["hardened"], name, op, world=world)
        assert result.status == expected


def test_s2_rules_and_live_files(report):
    assert len(report.s2) == 15
    for backend in BACKENDS:
        rows = [r for r in report.s2 if r.backend == backend]
        assert [r.rules for r in rows] == [5, 10, 25, 50, 100]
        for r in rows:
            assert r.status == "sat" and 1 <= r.k <= 3
            positive(r.solve_ms, r.bmc_ms, r.harden_ms, r.dfa_ms)
            assert r.bmc_ms >= r.solve_ms
            # Each distinct literal adds a terminal state to start, /ws and sink.
            assert (r.residual_count, r.d_sel) == (r.rules + 3, 2)
            paths, world, _ = bench._flat(r.rules)
            profile = bench._ir(backend, bench._input(backend, paths), "raw")
            if backend == "landlock":
                grants = [rule.path for rule in profile.landlock.installed_rules()]
            elif backend == "bwrap":
                grants = list(profile.bwrap.effective_vfs())
            else:
                grants = [rule.filter.path for rule in profile.sbpl.rules]
            assert grants == list(paths) == [n.path for n in world.initial[1:]]


def test_s3_contracted_worlds(report):
    selectors = (Glob("/ws/**/item"),)
    dfa = ResidualAutomaton(selectors)
    assert len(report.s3) == 8
    for variant in VARIANTS:
        rows = [r for r in report.s3 if r.profile == variant]
        assert [r.depth for r in rows] == [3, 6, 10, 15]
        for r in rows:
            path = "/ws" + "/dir" * (r.depth - 2) + "/item"
            short = contract_path(path, selectors)
            assert dfa.residual(path) == dfa.residual(short)
            assert dfa.membership(short) == (True,)
            assert r.contracted_depth == len(short) <= r.d_sel == dfa.d_sel
            assert r.nodes == r.depth + 1
            assert r.contracted_nodes == len(short) + 1 < r.nodes
            assert r.node_reduction == pytest.approx(1 - r.contracted_nodes / r.nodes)
            assert r.status == r.contracted_status == ("sat" if variant == "raw" else "unsat")
            assert r.solve_ms == median(r.full_trials)
            assert r.contracted_ms == median(r.contracted_trials)
            positive(*r.full_trials, *r.contracted_trials, r.speedup)
            assert r.speedup == r.solve_ms / r.contracted_ms


def test_s4_property_queries_and_directions(report):
    samples = report.s4_samples
    assert len(samples) == 72
    assert {(s.property, s.backend) for s in samples} == set(product(PROPERTIES, BACKENDS))
    for s in samples:
        assert s.status in ("sat", "unsat")
        positive(s.solve_ms)
        if s.property != "P2":
            assert s.status == ("sat" if s.profile == "raw" else "unsat")
            assert not s.comparison_backend and not s.comparison_profile
    pairs = {(s.backend, s.comparison_backend, s.profile, s.comparison_profile, s.k)
             for s in samples if s.property == "P2"}
    assert pairs == {(a, b, x, y, k) for a, b in permutations(BACKENDS, 2)
                     for x, y, k in product(VARIANTS, VARIANTS, (1, 2))}


def test_s4_independent_percentiles_and_marginals(report):
    groups = set(product((*PROPERTIES, "all"), (*BACKENDS, "all"))) - {("all", "all")}
    assert {(r.property, r.backend) for r in report.s4} == groups
    assert len(report.s4) == len(groups)
    for r in report.s4:
        values = sorted(s.solve_ms for s in report.s4_samples
                        if r.property in ("all", s.property) and r.backend in ("all", s.backend))
        assert r.n == len(values)
        assert 0 < r.min_ms <= r.p50_ms <= r.p90_ms <= r.max_ms
        assert (r.min_ms, r.max_ms, r.p50_ms) == (values[0], values[-1], median(values))
        j = 0.9 * (r.n - 1)
        i = math.floor(j)
        assert r.p90_ms == pytest.approx(values[i] + (j - i) * (values[i + 1] - values[i]))


def test_json_roundtrip_and_environment(report, exports):
    assert not report.quick
    assert report.python_version == platform.python_version()
    assert report.z3_version == z3.get_version_string()
    raw = (exports / "scale-report.json").read_text(encoding="utf-8")
    assert json.loads(raw) == report.to_dict()
    restored = ScaleReport.from_dict(json.loads(raw))
    assert report == restored == ScaleReport.from_json(raw)
    assert restored.to_json() == raw
    for rows in (report.s1, report.s2, report.s3, report.s4, report.s4_samples):
        for row in rows:
            assert type(row).from_dict(row.to_dict()) == row


def test_cli_replay_byte_for_byte(exports, tmp_path, monkeypatch):
    def forbid_solver(**kwargs):
        pytest.fail("replay called the solver")

    monkeypatch.setattr(bench, "run_suite", forbid_solver)
    replay = tmp_path / "new"
    assert cli.main(["--from-json", str(exports / "scale-report.json"),
                     "--out-dir", str(replay)]) == 0
    for root in (exports, replay):
        assert {p.name for p in root.iterdir()} == FILES
    for name in FILES:
        assert (exports / name).read_bytes() == (replay / name).read_bytes()


def test_cli_quick(tmp_path):
    assert cli.main(["--quick", "--out-dir", str(tmp_path)]) == 0
    data = ScaleReport.from_json((tmp_path / "scale-report.json").read_text(encoding="utf-8"))
    assert data.quick
    assert len(data.s1) == 24 and all(len(r.plain_trials) == 1 for r in data.s1)
    assert {r.rules for r in data.s2} == {5, 10, 25}
    assert len(data.s3) == 8 and len(data.s4_samples) == 36


@pytest.mark.parametrize("filename", CSV_FILES)
def test_csv_header_counts_and_values(exports, report, filename):
    experiment, header = CSV_FILES[filename]
    expected = getattr(report, experiment)
    with (exports / filename).open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        assert reader.fieldnames == header.split()
        rows = list(reader)
    assert len(rows) == len(expected)
    for row, data in zip(rows, expected):
        for name, value in row.items():
            raw = getattr(data, name)
            assert value == (str(raw) if raw is not None else "")


def test_tables_and_escaping(report, exports):
    md = (exports / "scale-tables.md").read_text(encoding="utf-8")
    tex = (exports / "scale-tables.tex").read_text(encoding="utf-8")
    assert md == render_markdown(report)
    assert tex == render_latex(report)
    sections = md.split("\n## ")[1:]
    assert len(sections) == 4
    assert "&#124;im(R)&#124;" in md
    for section, rows in zip(sections, (report.s1, report.s2, report.s3, report.s4)):
        lines = [line for line in section.splitlines() if line.startswith("|")]
        assert len(lines) == len(rows) + 2
        assert all(line.endswith("|") and line.count("|") == lines[0].count("|") for line in lines)
        assert all(re.fullmatch(r"---:?", cell.strip()) for cell in lines[1].split("|")[1:-1])
    assert len(set(re.findall(r"\\label\{(tab:scale-[^}]+)\}", tex))) == 4
    for cmd in (r"\begin{table}", r"\end{table}", r"\caption{", r"\begin{tabular}",
                r"\end{tabular}", r"\toprule", r"\midrule", r"\bottomrule"):
        assert tex.count(cmd) == 4
    for block in tex.split(r"\begin{table}")[1:]:
        assert block.index(r"\toprule") < block.index(r"\midrule") < block.index(r"\bottomrule")
        columns = re.search(r"\\begin\{tabular\}\{@\{\}([lr]+)@\{\}\}", block)[1]
        body = [line for line in block.splitlines() if line.endswith(r"\\")]
        assert all(line.count("&") + 1 == len(columns) for line in body)
        assert block.count("{") == block.count("}")
    assert r"$D_{\mathrm{sel}}(P)$" in tex and r"$|\mathrm{im}(R)|$" in tex
    assert r"Saved (\%)" in tex
    special = replace(report, s4=[replace(report.s4[0], backend="a_b&c#1%|x")])
    assert r"a\_b\&c\#1\%\textbar{}x" in render_latex(special)
    assert "a_b&c#1%&#124;x" in render_markdown(special)


def test_no_machine_paths_or_identifiers(exports):
    for path in exports.iterdir():
        content = path.read_text(encoding="utf-8")
        assert not re.search(r"/(?:Users|home|private|tmp|var|opt|Volumes)/|[A-Z]:[\\/]", content)
        assert not any(word in content for word in (".venv", "agent-pool", "hostname", "cwd"))
