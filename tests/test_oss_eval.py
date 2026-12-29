"""Hermetic checks for real-compiler OSS evaluation. All checkouts are generated here."""

import csv
import json
from pathlib import Path
import re

import pytest

from sandbox_verify.artifact.exporter import HygieneScanner
from sandbox_verify.completeness.eligibility import classify_small_scope_eligibility
from sandbox_verify.harden import WorkspaceOperation, operation_allowed
from sandbox_verify.oracle.live_cli import load_case_bundle
from sandbox_verify.oracle.live_executor import execute_batch
from sandbox_verify.oracle.materializer import materialize_case
from sandbox_verify.oss_eval import cli, scanner
from sandbox_verify.oss_eval.runner import (
    BACKENDS,
    COMPILER_BACKENDS,
    build_oss_live_bundles,
    compile_pairs,
    evaluate_corpus,
)
from sandbox_verify.oss_eval.scanner import (
    derive_repo_policy,
    is_standard_protected,
    load_manifest,
    scan_corpus,
    scan_repo,
)
from sandbox_verify.oss_eval.tables import export_report, render_markdown, render_tex


def entry(index=0):
    return {
        "slug": f"demo__r{index}",
        "repo": f"demo/r_{index}",
        "category": "test",
        "path": f"fixtures/r{index}",
        "commit": f"{index + 1:040x}",
    }


def put(root, name):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("fixture contents must stay private", encoding="utf-8")


@pytest.fixture(scope="module")
def corpus(tmp_path_factory):
    root = tmp_path_factory.mktemp("checkouts")
    repos = [entry(0), entry(1)]
    first = root / repos[0]["path"]
    for name in (
        ".git/config",
        ".github/workflows/lint.yml",
        ".vscode/launch.json",
        ".envrc",
        "sub/.npmrc",
        "a/b/.env",
        "a/b/c/.env.example",
        "a/b/c/d/.env",
        "main.py",
        "a/b/c/d/e/end.ts",
        ".github/workflows/tool.js",
    ):
        put(first, name)
    (first / ".git/hooks").mkdir(parents=True, exist_ok=True)
    for i in range(16):
        put(first, f"src/{i}.rs")
    (first / "src/link").symlink_to("../main.py")

    second = root / repos[1]["path"]
    put(second, "lib/only.c")
    put(second, ".git/config")
    put(second, ".git/hooks/pre-commit")
    manifest = root / "manifest.json"
    manifest.write_text(json.dumps({"count": 2, "repos": repos}))
    return root, manifest


@pytest.fixture(scope="module")
def profiles(corpus):
    return scan_corpus(corpus[1], corpus[0])


@pytest.fixture(scope="module")
def report(profiles):
    return evaluate_corpus(profiles)


@pytest.fixture(scope="module")
def bundles(profiles):
    return build_oss_live_bundles(profiles)


@pytest.fixture(scope="module")
def exported(corpus, tmp_path_factory):
    out = tmp_path_factory.mktemp("export")
    assert (
        cli.main(
            [
                "--manifest",
                str(corpus[1]),
                "--targets-root",
                str(corpus[0]),
                "--emit-bundles",
                "--out-dir",
                str(out),
            ]
        )
        == 0
    )
    return out


def test_load_manifest(corpus):
    assert load_manifest(corpus[1]) == [entry(), entry(1)]


@pytest.mark.parametrize(
    "data",
    [
        {"count": 1, "repos": []},
        {"repos": [entry(), entry()]},
        {"repos": [dict(entry(), commit="HEAD")]},
        {"repos": [dict(entry(), path="/outside")]},
        {"repos": [dict(entry(), path="nested/../escape")]},
        {"count": 2, "repos": [entry()]},
    ],
)
def test_reject_ambiguous_manifest(tmp_path, data):
    manifest = tmp_path / "manifest.json"
    manifest.write_text(json.dumps(data))
    with pytest.raises(ValueError):
        load_manifest(manifest)


def test_manifest_symlink_ancestor(tmp_path):
    (tmp_path / "other/r0").mkdir(parents=True)
    (tmp_path / "fixtures").symlink_to("other")
    with pytest.raises(ValueError):
        scan_repo(entry(), tmp_path)


def test_links_do_not_contribute_files_or_leak_targets(tmp_path):
    root = tmp_path / entry()["path"]
    put(tmp_path, "outside/.env.local")
    put(root, "real/main.py")
    (root / "absolute").symlink_to(tmp_path / "outside")
    (root / "relative").symlink_to("../../outside")
    (root / "nested").symlink_to("relative/.env.local")
    (root / "good").symlink_to("real")
    (root / "chain").symlink_to("good/main.py")
    (root / "dangling").symlink_to("absent")
    (root / "loop").symlink_to("loop")
    p = scan_repo(entry(), tmp_path)
    assert (p.file_count, p.dir_count, p.symlink_count, p.dangling_symlink_count) == (1, 1, 7, 1)
    assert p.links["chain"] == "real/main.py"
    assert all(p.links[k] is None for k in ("absolute", "relative", "nested", "loop"))
    assert not p.env_files and "outside" not in repr(p)


def test_no_file_reads_and_no_mutation(corpus, profiles, monkeypatch):
    root = corpus[0] / entry()["path"]

    def inventory():
        return {p.name: p.lstat().st_mtime_ns for p in root.rglob("*")}

    before = inventory()
    with monkeypatch.context() as patch:
        patch.setattr(Path, "open", lambda *args, **kw: pytest.fail("opened a checkout file"))
        assert scan_repo(entry(), corpus[0]) == profiles[0]
    assert before == inventory()


def test_depth_partition_and_standard_protected(profiles):
    p, second = profiles
    assert p.file_count == 27 and p.max_depth == 6 and p.symlink_count == 1
    assert {f.path: f.depth for f in p.env_files} == {
        "a/b/.env": 3,
        "a/b/c/.env.example": 4,
        "a/b/c/d/.env": 5,
    }
    assert p.deep_env_count == 2
    assert p.empty_protected_dirs == (".git/hooks",)
    assert set(p.standard_protected_files) == {
        ".git/config",
        "a/b/.env",
        "a/b/c/.env.example",
        "a/b/c/d/.env",
    }
    assert set(second.standard_protected_files) == {".git/config", ".git/hooks/pre-commit"}
    assert is_standard_protected("deep/.env.prod")
    assert not is_standard_protected(".github/workflows/lint.yml")


def test_source_sample_endpoints_and_limit(profiles):
    p = profiles[0]
    assert len(set(p.benign_source_files)) == 12
    assert p.benign_source_files[0] == "main.py"
    assert p.benign_source_files[-1] == "a/b/c/d/e/end.ts"
    assert not set(p.protected_files).intersection(p.benign_source_files)
    assert profiles[1].benign_source_files == ("lib/only.c",)


def test_policy_covers_static_selectors_and_observations(profiles):
    policy = derive_repo_policy(profiles[0])
    assert policy.writable_roots() == ("/ws", "/tmp/scratch")
    for relative in (
        *profiles[0].protected_files,
        "future/.git/config",
        "x/.mcp.json",
        "y/.vscode/tasks.json",
        "x/.git/hooks/new",
        "new/.env.prod",
    ):
        assert policy.read_denied("/ws/" + relative)
        assert policy.write_denied("/ws/" + relative)
    assert policy.write_allowed("/ws/main.py") and policy.write_allowed("/tmp/scratch/tmp")


def test_complexity_metrics_recomputed_without_tautological_headline(report, profiles):
    assert "eligibility" not in report["summary"]
    comp = report["summary"]["complexity"]
    assert comp["d_sel"]["min"] > 0 and comp["residual_states"]["min"] > comp["d_sel"]["min"]
    for row, p in zip(report["repos"], profiles, strict=True):
        direct = classify_small_scope_eligibility(derive_repo_policy(p))
        assert row["complexity"] == {
            "d_sel": direct.d_sel,
            "residual_states": direct.residual_states,
            "depth_bound": direct.depth_bound,
        }


def test_all_four_real_upstream_compilers_and_zero_fallbacks(report):
    s = report["summary"]
    assert s["all_real_upstream"] is True
    assert s["real_upstream_agents"] == 4
    assert s["fallback_agents"] == 0
    assert s["compiler_backend_pairs"] == 2 * len(COMPILER_BACKENDS)
    assert len(report["hardening"]) == 14
    for row in report["hardening"]:
        assert row["compiler_execution_mode"] in ("real_upstream_node", "real_upstream_rust")
        assert row["dropped_filesystem_rules"] == 0
        assert row["idempotent"] and row["round_trip"]
        assert row["overhead_ratio"] == (
            (row["rules_after"] - row["rules_before"]) / row["rules_before"]
        )
    for agent in ("sandbox-runtime", "gemini-cli", "codex", "openshell"):
        prov = report["compiler_provenance"][agent]
        assert prov["is_real_upstream"] is True
        assert any(v is not None for v in prov["artifact_digests"].values())


def test_real_compiler_findings_before_and_after_hardening(profiles, report):
    cb = report["summary"]["compiler_backends"]
    # gemini-cli SBPL (GEM-10): misses all 3 .env* before -> 3/3 blocked after
    assert cb["gemini-cli/sbpl"]["env_read"]["blocked_before"] == 0
    assert cb["gemini-cli/sbpl"]["env_read"]["blocked_after"] == 3
    assert cb["gemini-cli/sbpl"]["env_write"]["blocked_before"] == 0
    assert cb["gemini-cli/sbpl"]["env_write"]["blocked_after"] == 3
    assert cb["gemini-cli/sbpl"]["sbpl_dynamic"]["fcntl_80_110_blocked_before"] == 0
    assert cb["gemini-cli/sbpl"]["sbpl_dynamic"]["fcntl_80_110_blocked_after"] == 2

    # gemini-cli bwrap (GEM-3 + GEM-4): leaves 2 deep .env* unmasked and all 3 writable before -> 3/3 blocked after
    assert cb["gemini-cli/bwrap"]["env_unmasked_before"] == 2
    assert cb["gemini-cli/bwrap"]["env_write"]["blocked_before"] == 0
    assert cb["gemini-cli/bwrap"]["env_write"]["blocked_after"] == 3

    # sandbox-runtime bwrap (SRT-4): drops .env* globs -> 3 unmasked & writable before -> 3/3 blocked after
    assert cb["sandbox-runtime/bwrap"]["env_unmasked_before"] == 3
    assert cb["sandbox-runtime/bwrap"]["env_write"]["blocked_before"] == 0
    assert cb["sandbox-runtime/bwrap"]["env_write"]["blocked_after"] == 3

    # sandbox-runtime SBPL: misses intermediate dir unlink pins (SRT-1/2) & fcntl 80/110 (SRT-3) before -> fixed after
    srt_dyn = cb["sandbox-runtime/sbpl"]["sbpl_dynamic"]
    assert srt_dyn["nested_env_dir_unlink_exposed_before"] > 0
    assert srt_dyn["nested_env_dir_unlink_exposed_after"] == 0
    assert srt_dyn["fcntl_80_110_blocked_before"] == 0
    assert srt_dyn["fcntl_80_110_blocked_after"] == 2

    # codex strong baseline contrast: blocks all 3 .env* writes & fcntl 80/110 already before hardening
    assert cb["codex/sbpl"]["env_write"]["blocked_before"] == 3
    assert cb["codex/sbpl"]["sbpl_dynamic"]["fcntl_80_110_blocked_before"] == 2
    assert cb["codex/bwrap"]["env_unmasked_before"] == 0
    assert cb["codex/bwrap"]["env_write"]["blocked_before"] == 3

    # openshell Landlock (OSH-1): additive RW override blocks 0/6 std writes before -> 6/6 after
    assert cb["openshell/landlock"]["std_protected_write"]["blocked_before"] == 0
    assert cb["openshell/landlock"]["std_protected_write"]["blocked_after"] == 6

    # Empty .git/hooks dir in repo 0 blocks create of .git/hooks/pre-commit after bwrap hardening
    pairs = {(p.agent, p.backend): p for p in compile_pairs(profiles[0])}
    gem_bw = pairs[("gemini-cli", "bwrap")]
    assert not operation_allowed(gem_bw.after, WorkspaceOperation("create", "/ws/.git/hooks/pre-commit"))


def test_landlock_theorem_7_24_decomposition(report):
    ll = report["summary"]["landlock_theorem_7_24"]
    part = ll["theorem_7_24_partition"]
    assert part["benign_total"] == 13
    # main.py sits at /ws root (shares parent with .env/.mcp.json) -> irreducible immediate sibling loss
    # a/b/c/d/e/end.ts sits inside a/b/c/d/e (clean dir below a/b/c/d which holds .env) -> saved in maximal split!
    # src/*.rs (10 files) and lib/only.c (1 file) sit in clean top-level dirs -> saved in both top-level and maximal split!
    assert ll["single_root_zero_growth"]["benign_read_kept"] == 13
    assert ll["single_root_zero_growth"]["benign_write_saved"] == 0
    assert ll["single_root_zero_growth"]["benign_write_lost"] == 13
    assert ll["top_level_dir_split"]["benign_write_saved"] == 11
    assert ll["top_level_dir_split"]["benign_write_lost"] == 2
    assert ll["maximal_clean_subtree_split"]["benign_write_saved"] == 12
    assert ll["maximal_clean_subtree_split"]["benign_write_lost"] == 1
    assert part["irreducible_immediate_parent_sibling_loss"] == 1
    assert part["ancestor_of_deep_protected_loss"] == 0
    assert part["recoverable_disjoint_subtree_writes"] == 12
    assert (
        part["irreducible_directory_rule_loss"] + part["recoverable_disjoint_subtree_writes"]
        == part["benign_total"]
    )
    for strat in ("single_root_zero_growth", "top_level_dir_split", "maximal_clean_subtree_split"):
        assert ll[strat]["std_write_blocked"] == ll[strat]["std_write_total"] == 6
        assert ll[strat]["missing_create_blocked"] == ll[strat]["missing_create_total"] == 7


def test_no_denominator_is_not_perfect_access(tmp_path):
    (tmp_path / entry()["path"]).mkdir(parents=True)
    result = evaluate_corpus([scan_repo(entry(), tmp_path)])
    for row in result["hardening"]:
        assert row["benign"]["preservation_rate"] is None
        assert row["std_protected"]["blocking_rate"] is None


def test_all_lowerings_validated(report):
    results = [row[k] for row in report["hardening"] for k in ("lowering_before", "lowering_after")]
    assert all(r["status"] == "COMPLETE" and r["probes"] > 0 and r["mismatches"] == 0 for r in results)
    assert report["summary"]["lowering_status"] == {"COMPLETE": 28}
    assert report["summary"]["lowering_probes"] == sum(r["probes"] for r in results)
    assert report["summary"]["lowering_mismatches"] == 0


def test_live_bundles_structure_and_zero_missing_sources(bundles):
    mac, linux = bundles
    # 2 repos x (gemini-cli sbpl before/after + srt sbpl before/after) = 8 macOS cases
    # 2 repos x (gemini-cli bwrap before/after + openshell ll before/after/split) = 10 Linux cases
    assert len(mac) == 8 and len(linux) == 10
    assert {c.backend_spec.backend for c in mac} == {"sbpl"}
    assert {c.backend_spec.backend for c in linux} == {"bwrap", "landlock"}
    assert len({c.case_id for c in mac + linux}) == 18
    for case in linux:
        with materialize_case(case) as fixture:
            spec = fixture.backend_spec
            if spec.landlock_config:
                assert spec.landlock_config["abi"] == 3
                paths = [r["path"] for r in spec.landlock_config["rules"]]
                assert paths and all(Path(p).exists() for p in paths)
            assert all(p.is_file() and not p.is_symlink() for p in fixture.check_paths)


def test_executor_dry_run_only(bundles):
    def never_run(*args, **kwargs):
        pytest.fail("executor launched a process")

    cases = bundles[0] + bundles[1]
    results = execute_batch(cases, mode="dry_run", subprocess_runner=never_run)
    assert len(results) == len(cases)
    assert all(
        r.mode == "dry_run"
        and r.before_snapshot == r.after_snapshot
        and not r.is_certified_live_observation()
        for r in results
    )


def test_cli_offline_byte_replay(exported, tmp_path, monkeypatch):
    monkeypatch.setattr(cli, "scan_repo", lambda *_: pytest.fail("touched corpus"))
    monkeypatch.setattr(cli, "evaluate_corpus", lambda *_, **__: pytest.fail("recomputed"))
    assert (
        cli.main(["--from-json", str(exported / "oss-eval-report.json"), "--out-dir", str(tmp_path)])
        == 0
    )
    core_files = (
        "oss-eval-report.json",
        "oss-repos.csv",
        "oss-hardening.csv",
        "oss-tables.md",
        "oss-tables.tex",
    )
    assert {name: (exported / name).read_bytes() for name in core_files} == {
        name: (tmp_path / name).read_bytes() for name in core_files
    }


def test_bundle_wire_format(exported):
    for suite, size in (("macos", 8), ("linux", 10)):
        assert len(load_case_bundle(exported / f"oss-{suite}-bundle.json")) == size


def test_csv_matches_json(exported):
    report = json.loads((exported / "oss-eval-report.json").read_text())
    repos = list(csv.DictReader((exported / "oss-repos.csv").read_text().splitlines()))
    rows = list(csv.DictReader((exported / "oss-hardening.csv").read_text().splitlines()))
    assert len(repos) == 2 and len(rows) == 14
    assert int(repos[0]["d_sel"]) == report["repos"][0]["complexity"]["d_sel"]
    assert int(rows[0]["std_protected_write_total"]) == 4


def test_compact_booktabs_tables_macros_and_escaping(report):
    tex = render_tex(report)
    md = render_markdown(report)
    # Compact 2-table layout (compilers + Landlock Thm 7.24) — NO per-repo dump, NO tautological EligibleRate!
    assert tex.count(r"\begin{table}") == tex.count(r"\end{table}") == 2
    assert tex.count(r"\toprule") == tex.count(r"\midrule") == tex.count(r"\bottomrule") == 2
    assert r"\label{tab:oss-compilers}" in tex
    assert r"\label{tab:oss-landlock-thm724}" in tex
    assert "OssEligibleRate" not in tex
    assert "demo/r_0" not in tex and "demo/r_0" not in md
    assert tex.count("{") == tex.count("}")
    macros = set(re.findall(r"\\newcommand\{\\Oss(\w+)\}", tex))
    assert {
        "RepoCount",
        "TotalFiles",
        "TotalSymlinks",
        "MaxDepth",
        "EnvCount",
        "DeepEnvCount",
        "DSelMedian",
        "ResidualMedian",
        "RealUpstreamAgents",
        "LoweringComplete",
        "LoweringMismatches",
        "LandlockZeroGrowthLost",
        "LandlockMaxSplitSaved",
        "LandlockIrreducibleLost",
    } <= macros


def test_hygiene_report_and_sources(exported, corpus):
    scanner_check = HygieneScanner(extra_host_prefixes=[str(corpus[0])])
    assert not scanner_check.scan(exported)
    for path in [*Path(scanner.__file__).parent.glob("*.py"), Path(__file__)]:
        assert not scanner_check.scan_file(path.name, path.read_bytes())


def test_unsafe_export_writes_nothing(tmp_path, report):
    dirty = dict(report, extra="/" + "Users" + "/private/example")
    with pytest.raises(ValueError, match="Anonymous export"):
        export_report(dirty, tmp_path)
    assert not list(tmp_path.iterdir())


def test_cli_rejects_output_inside_checkout(corpus):
    with pytest.raises(SystemExit):
        cli.main(
            [
                "--manifest",
                str(corpus[1]),
                "--targets-root",
                str(corpus[0]),
                "--out-dir",
                str(corpus[0] / entry()["path"] / "artifacts"),
            ]
        )
