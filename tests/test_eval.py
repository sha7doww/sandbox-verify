"""Regression tests for the synthetic paper evaluation. No OS sandbox required."""

import json
import re
import subprocess
import sys
from dataclasses import replace
from statistics import median

import pytest

from sandbox_verify.completeness.residuals import Glob, Literal, ResidualAutomaton, Subpath
from sandbox_verify.eval import cli
from sandbox_verify.eval.complexity import (
    analyze_policy,
    contract_probe,
    deep_probes,
    evaluate_corpus,
    summarize_complexity,
)
from sandbox_verify.eval.corpus import (
    CATEGORIES,
    HIERARCHY,
    OVERLAP,
    WORKSPACE,
    build_benchmark_corpus,
    corpus_from_json,
    corpus_to_json,
    filter_corpus,
    parse_selector,
    summarize_corpus,
)
from sandbox_verify.eval.parser_bench import (
    HardeningMetricRow,
    OracleMetricRow,
    VerificationMetricRow,
    benchmark_parser,
    parser_fixtures,
    run_parser_benchmarks,
)
from sandbox_verify.eval.tables import (
    EvaluationReport,
    escape_latex,
    render_json,
    render_latex,
    render_markdown,
)

CORPUS = build_benchmark_corpus()


@pytest.fixture(scope="module")
def report():
    return EvaluationReport(
        corpus=CORPUS, complexity=evaluate_corpus(CORPUS), parsers=run_parser_benchmarks(),
    )


def test_corpus_design_and_filters():
    stats = summarize_corpus(CORPUS)
    assert len(CORPUS) == len({p.benchmark_id for p in CORPUS}) == 25
    assert stats["categories"] == dict(zip(CATEGORIES, (4, 5, 4, 4, 4, 4), strict=True))
    assert stats["selector_count"] == sum(len(p.selectors) for p in CORPUS)
    assert {"literal", "subpath", "globstar", "brace", "wildcard", "overlap", "multi_root",
            "deep_tree", "empty_dir", "nonexistent", "landlock_abi"} <= stats["features"].keys()
    assert [len(p.selectors) for p in filter_corpus(CORPUS, category=WORKSPACE)] == [5, 7, 9, 12]
    deep = filter_corpus(CORPUS, category=HIERARCHY)
    assert {s.count("/") for p in deep for s in p.selectors} == set(range(1, 7))
    assert [p.benchmark_id for p in filter_corpus(deep, tags=("nonexistent", "deep_tree"))] == [
        "missing-leaf"
    ]
    for p in filter_corpus(CORPUS, category=OVERLAP):
        assert "overlap" in p.feature_tags
        machine = ResidualAutomaton(map(parse_selector, p.selectors))
        assert any(
            allow and deny and a.endswith("Allow") and d == a[:-5] + "Deny"
            for output in machine.outputs
            for a, allow in zip(p.rule_kinds, output)
            for d, deny in zip(p.rule_kinds, output)
        )


def test_corpus_json_round_trip():
    payload = corpus_to_json(CORPUS)
    assert payload == corpus_to_json(build_benchmark_corpus())
    assert corpus_from_json(payload) == CORPUS
    assert json.loads(payload) == [p.to_dict() for p in CORPUS]
    with pytest.raises(ValueError, match="duplicate"):
        corpus_from_json(corpus_to_json(CORPUS[:1] * 2))
    with pytest.raises(ValueError, match="rule kind"):
        replace(CORPUS[0], rule_kinds=("Other",))


def test_selector_parsing_preserves_constructor_and_quoting():
    assert parse_selector("Literal(/dir/*(copy))") == Literal("/dir/*(copy)")
    assert parse_selector("Subpath(/)") == Subpath("/")
    assert parse_selector(r"Glob(/a/**/{b,c}/\?.txt)") == Glob(r"/a/**/{b,c}/\?.txt")


@pytest.mark.parametrize("text", [
    "Literal(relative)", "Glob(/a**b)", "Glob(/{a,})", "Subpath(/..)", "Glob(/",
    "ReadAllow(Literal(/a))", "/work", "Literal(/a//b)",
])
def test_invalid_selectors(text):
    with pytest.raises(ValueError):
        parse_selector(text)


@pytest.mark.parametrize("policy", CORPUS, ids=lambda p: p.benchmark_id)
def test_exact_metrics_and_all_deep_residuals(policy, report):
    row = next(r for r in report.complexity if r.benchmark_id == policy.benchmark_id)
    selectors = tuple(map(parse_selector, policy.selectors))
    machine = ResidualAutomaton(selectors)
    assert row.selector_count == len(selectors) == len(policy.rule_kinds)
    assert row.max_pattern_depth == policy.depth_tier == max(s.count("/") for s in policy.selectors)
    assert row.analysis_ms >= 0
    assert row.contraction_verified
    assert 0 <= row.d_sel < row.residual_count
    assert row.to_dict() == json.loads(json.dumps(row.to_dict()))

    # Compute shortest distances from transitions independently of representatives.
    reached = set()
    frontier = {0}
    depth = -1
    while frontier:
        depth += 1
        reached.update(frontier)
        frontier = {dst for src in frontier for dst in machine.transitions[src]} - reached
    assert (len(reached), depth) == (row.residual_count, row.d_sel)
    assert machine.metrics() == {"D_sel": row.d_sel, "residual_count": row.residual_count}

    layer = {0}
    assert row.probe_depth == depth + 4
    for _ in range(row.probe_depth):
        layer = {dst for src in layer for dst in machine.transitions[src]}
    probes = deep_probes(machine)
    assert len(probes) == row.contraction_cases == len(layer) > 0
    assert {machine.residual(path) for path in probes} == layer
    lengths = []
    for path in probes:
        assert len(path) == row.probe_depth
        short = contract_probe(machine, path)
        assert machine.residual(path) == machine.residual(short)
        assert machine.membership(path) == machine.membership(short)
        lengths.append(len(short))
    assert max(lengths) == row.max_contracted_depth <= row.d_sel


def test_written_roots_and_zero_depth_are_independent():
    policy = replace(CORPUS[0], selectors=("Subpath(/)",), aux_roots=("/a/b/c/d",))
    row = analyze_policy(policy)
    assert (row.max_pattern_depth, row.d_sel, row.residual_count) == (4, 0, 1)
    assert row.max_contracted_depth == 0


def test_loop_erasure_can_exceed_shortest_representative_bound():
    machine = ResidualAutomaton([Glob("/**/a/**"), Glob("/**/{a,b}/**")])
    probe = ("b", "a", "a", "a", "a")
    assert len(machine.contract_path(probe)) == 2 > machine.d_sel == 1
    short = contract_probe(machine, probe)
    assert short == ("a",)
    assert machine.membership(short) == machine.membership(probe) == (True, True)


def test_summary_nearest_rank_and_categories(report):
    rows = tuple(replace(row, analysis_ms=i) for i, row in enumerate(report.complexity, 1))
    summary = summarize_complexity(iter(rows))
    assert summary.overall.benchmark_count == 25
    assert summary.to_dict()["overall"]["analysis_ms"] == {
        "min": 1, "median": 13, "max": 25, "p95": 24,
    }
    assert tuple(summary.by_category) == CATEGORIES
    for category, stats in summary.by_category.items():
        subset = [r for r in rows if r.category == category]
        assert stats.benchmark_count == len(subset)
        for name in ("d_sel", "residual_count", "analysis_ms", "max_pattern_depth"):
            values = [getattr(r, name) for r in subset]
            dist = getattr(stats, name)
            assert (dist.min, dist.median, dist.max) == (min(values), median(values), max(values))
            assert dist.p95 == max(values)
    with pytest.raises(ValueError, match="empty"):
        summarize_complexity([])


def test_parser_scales_counts_and_json_fidelity(report):
    rows = {(r.backend, r.scale): r for r in report.parsers}
    assert len(rows) == len(report.parsers) == 12
    for backend in ("sbpl", "bwrap", "landlock"):
        for scale, count in (("small", 10), ("medium", 50), ("large", 200)):
            row = rows[backend, scale]
            assert row.rule_count == count
            expected_nodes = {"sbpl": 2 * count + 1, "bwrap": count + 2, "landlock": count + 1}
            assert row.ast_nodes == expected_nodes[backend]
    for fixture in parser_fixtures():
        row = rows[fixture.backend, fixture.scale]
        assert row.parse_success and row.round_trip_verified
        assert row.parse_ms >= 0 and row.round_trip_ms >= 0
        profile = fixture.parse()
        data = json.loads(json.dumps(profile.to_dict()))
        assert type(profile).from_dict(data) == profile


def test_realistic_inputs_preserve_structure(report):
    profiles = {f.backend: f.parse() for f in parser_fixtures() if f.scale == "realistic"}
    sbpl = profiles["sbpl"]
    filters = sbpl.rules[1].all_filters()
    assert [f.kind for f in filters] == ["require-all", "subpath", "require-not", "regex"]
    assert (filters[1].param_name, filters[1].value) == ("ROOT", "/work")
    assert filters[-1].is_regex_literal and filters[-1].value.endswith(r"\.tmp$")
    assert sbpl.rules[-1].modifiers[0].kind == "no-report"
    overlays = profiles["bwrap"].mounts_for_dest("/work/cache")
    assert [(m.order, m.op) for m in overlays] == [(3, "--tmpfs"), (4, "--ro-bind")]
    assert (overlays[0].perms, overlays[0].size) == ("0750", 1048576)
    landlock = profiles["landlock"]
    assert landlock.abi_version == 3
    marked_paths = {
        parse_selector(selector).path
        for policy in filter_corpus(CORPUS, tags=("landlock_abi",))
        for selector in policy.selectors
    }
    assert marked_paths == {Literal(rule.configured_path).path for rule in landlock.rules}
    assert landlock.skipped_paths[0].configured_path == "/work/out"
    assert all(rule.access.flag_names() == rule.access_flags for rule in landlock.rules)
    assert {r.backend: r.ast_nodes for r in report.parsers if r.scale == "realistic"} == {
        "sbpl": 14, "bwrap": 7, "landlock": 5,
    }


def test_parser_rejects_missing_records_and_lossy_decode(monkeypatch):
    fixture = next(parser_fixtures())
    with pytest.raises(ValueError, match="record count"):
        benchmark_parser(replace(fixture, expected_count=11))
    profile_type = type(fixture.parse())
    monkeypatch.setattr(profile_type, "from_dict", lambda data: profile_type())
    with pytest.raises(ValueError, match="lossy"):
        benchmark_parser(fixture)


def test_deterministic_json_and_measured_time(monkeypatch):
    ticks = iter(range(0, 10**12, 2345000))
    monkeypatch.setattr("sandbox_verify.eval.perf_counter_ns", lambda: next(ticks))

    def run():
        return render_json(EvaluationReport(
            corpus=CORPUS[:1], complexity=evaluate_corpus(CORPUS[:1]),
            parsers=(benchmark_parser(next(parser_fixtures())),),
        ))

    payload = run()
    data = json.loads(payload)
    assert payload == run() == json.dumps(data, indent=2, sort_keys=True) + "\n"
    assert data["schema_version"] == "1.0"
    assert data["complexity"][0]["analysis_ms"] == 2.345
    assert data["parsers"][0]["parse_ms"] == data["parsers"][0]["round_trip_ms"] == 2.345


def test_pluggable_table_and_escaping(report):
    assert "Table 3" not in render_markdown(report)
    assert "tab:eval-results" not in render_latex(report)
    extended = replace(
        report,
        verification=(VerificationMetricRow("mod_#1", "a&b", "ok {100%}", 1.25),),
        hardening=(HardeningMetricRow("mod_#1", "a&b", 3, 2),),
        oracle=(OracleMetricRow("mod_#1", "a&b", "left|right", 0.5),),
    )
    tex = render_latex(extended)
    md = render_markdown(extended)
    data = json.loads(render_json(extended))
    assert EvaluationReport.from_json(render_json(extended)) == extended
    assert data["hardening"][0]["rules_changed"] == 3
    assert r"mod\_\#1 & a\&b & ok \{100\%\} & 1.250" in tex
    assert r"left\|right" in md and "3 rules changed" in md
    assert escape_latex("\\~^$") == r"\textbackslash{}\textasciitilde{}\textasciicircum{}\$"
    assert tex.count(r"\begin{tabular}") == tex.count(r"\end{tabular}") == 3
    for command in ("toprule", "midrule", "bottomrule", "caption", "label"):
        assert tex.count("\\" + command) == 3
    # Alignment separators are syntax. No unescaped specials may appear in cell data.
    assert not re.search(r"(?<!\\)[_%&#]", tex.replace(" & ", ""))
    sections = md.strip().split("### Table ")[1:]
    assert len(sections) == 3
    for section, width, count in zip(sections, (6, 6, 5), (7, 12, 3)):
        lines = [line for line in section.splitlines() if line.startswith("|")]
        assert len(lines) == count + 2
        for line in lines:
            assert line.endswith("|")
            assert len(re.findall(r"(?<!\\)\|", line)) == width + 1
        assert all(re.fullmatch(":?---:?", x.strip()) for x in lines[1].split("|")[1:-1])


def test_one_downstream_stage_only():
    report = EvaluationReport(oracle=(OracleMetricRow("build", "ast", "observed", 1.0),))
    assert render_markdown(report).count("| Oracle |") == 1
    assert render_latex(report).count(r"\begin{table}") == 1
    assert "| Hardening |" not in render_markdown(report)


@pytest.mark.parametrize("fmt,name", [
    ("json", "eval-report.json"), ("md", "eval-tables.md"), ("tex", "eval-tables.tex"),
])
def test_cli_selects_one_format(tmp_path, report, monkeypatch, fmt, name):
    monkeypatch.setattr(cli, "evaluate_corpus", lambda policies: report.complexity)
    monkeypatch.setattr(cli, "run_parser_benchmarks", lambda: report.parsers)
    cli.main(["--out-dir", str(tmp_path), "--format", fmt])
    assert list(tmp_path.iterdir()) == [tmp_path / name]


def test_cli_replay_does_not_remeasure(tmp_path, report, monkeypatch):
    saved = tmp_path / "saved.json"
    saved.write_text(render_json(report), encoding="utf-8")
    monkeypatch.setattr(cli, "build_benchmark_corpus", lambda: pytest.fail("reran benchmarks"))
    out = tmp_path / "replay"
    cli.main(["--from-json", str(saved), "--out-dir", str(out), "--format", "all"])
    assert (out / "eval-report.json").read_bytes() == saved.read_bytes()
    assert (out / "eval-tables.tex").read_text(encoding="utf-8") == render_latex(report)
    assert (out / "eval-tables.md").read_text(encoding="utf-8") == render_markdown(report)
    with pytest.raises(ValueError, match="schema"):
        EvaluationReport.from_json('{"schema_version": "0"}')


def test_cli_end_to_end(tmp_path):
    out = tmp_path / "artifacts"
    subprocess.run(
        [sys.executable, "-m", "sandbox_verify.eval.cli", "--out-dir", str(out)],
        check=True,
    )
    assert {p.name for p in out.iterdir()} == {"eval-report.json", "eval-tables.md", "eval-tables.tex"}
    payload = (out / "eval-report.json").read_text(encoding="utf-8")
    recovered = EvaluationReport.from_json(payload)
    assert recovered.corpus == CORPUS
    assert len(recovered.complexity) == 25 and len(recovered.parsers) == 12
    assert render_json(recovered) == payload
    assert render_markdown(recovered) == (out / "eval-tables.md").read_text(encoding="utf-8")
    assert render_latex(recovered) == (out / "eval-tables.tex").read_text(encoding="utf-8")
    assert all(str(tmp_path) not in p.read_text(encoding="utf-8") for p in out.iterdir())
