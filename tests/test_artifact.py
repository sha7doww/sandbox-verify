"""In-memory hardening metrics and anonymous export regression tests."""

from __future__ import annotations

import hashlib
import json
import runpy
import sys
import tarfile
from dataclasses import replace
from pathlib import Path
from statistics import median

import pytest

from sandbox_verify.artifact.exporter import HygieneScanner, export_artifact
from sandbox_verify.artifact.hardening_study import run_hardening_study, to_hardening_metric_rows
from sandbox_verify.eval import tables
from sandbox_verify.eval.corpus import build_benchmark_corpus


@pytest.fixture(scope="module")
def study():
    return run_hardening_study()


def test_complete_study(study):
    corpus = build_benchmark_corpus()
    assert len(corpus) == 25
    assert len(study.rows) == 75
    assert [(r.benchmark_id, r.backend) for r in study.rows] == [
        (p.benchmark_id, b) for p in corpus for b in ("sbpl", "bwrap", "landlock")
    ]
    assert json.loads(study.to_json()) == study.to_dict()
    for row in study.rows:
        assert row.idempotent_verified and row.round_trip_parsed
        assert row.transforms_applied and row.rules_changed > 0
        assert row.diagnostic_counts_by_severity["error"] == 0
        assert row.wall_clock_ms > 0
        assert row.rule_overhead_ratio == (
            row.rule_count_after - row.rule_count_before
        ) / row.rule_count_before
        assert row.benign_ops_total == row.benign_ops_allowed_before > 0
        assert 0 <= row.benign_ops_allowed_after <= row.benign_ops_allowed_before
        assert row.false_block_rate == pytest.approx(
            1 - row.benign_ops_allowed_after / row.benign_ops_allowed_before
        )
        assert row.protected_ops_blocked_before < row.protected_ops_blocked_after
        assert row.protected_ops_blocked_after == row.protected_ops_total
        assert not row.control_blocked_before and row.control_blocked_after


def test_study_aggregates(study):
    for backend, summary in study.summary.items():
        rows = [r for r in study.rows if r.backend == backend]
        assert summary["total_policies"] == len(rows) == 25
        assert summary["idempotence_rate"] == summary["round_trip_rate"] == 1
        assert summary["protected_blocking_rate_before"] < 1
        assert summary["protected_blocking_rate_after"] == 1
        exclusions = summary["corpus_write_exclusions"]
        assert exclusions["total"] == exclusions["blocked_after"] == sum(
            p.rule_kinds.count("WriteDeny") for p in build_benchmark_corpus()
        )
        assert exclusions["blocked_before"] == sum(r.protected_ops_blocked_before for r in rows)
        overhead = [r.rule_overhead_ratio for r in rows]
        for statistic in (min, median, max):
            assert summary["rule_overhead_ratio"][statistic.__name__] == statistic(overhead)
        for case in ("isolated", "shared_ancestor"):
            group = [r for r in rows if r.scenario == case]
            measured = summary["benign_by_scenario"][case]
            assert measured["total_policies"] == len(group) > 0
            old = sum(r.benign_ops_allowed_before for r in group)
            new = sum(r.benign_ops_allowed_after for r in group)
            assert old > 0 and new > 0
            assert measured["false_block_rate"] == (old - new) / old
    landlock = study.summary["landlock"]["benign_by_scenario"]
    assert landlock["isolated"]["lost"] == 0 < landlock["shared_ancestor"]["lost"]


def test_repeated_study(study):
    second = run_hardening_study()
    assert study.summary == second.summary
    assert [replace(r, wall_clock_ms=0) for r in study.rows] == [
        replace(r, wall_clock_ms=0) for r in second.rows
    ]


def test_hardening_table(study):
    metrics = to_hardening_metric_rows(study)
    for row, metric in zip(study.rows, metrics, strict=True):
        assert metric == tables.HardeningMetricRow(
            row.benchmark_id, row.backend, row.rules_changed, row.wall_clock_ms
        )
    table = tables.EvaluationReport(hardening=metrics)
    assert tables.EvaluationReport.from_json(tables.render_json(table)) == table
    md, tex = tables.render_markdown(table), tables.render_latex(table)
    assert "Table 3." in md and md.count("| Hardening |") == 75
    assert tex.count("Hardening & ") == 75
    for token in (r"\toprule", r"\midrule", r"\bottomrule", r"\label{tab:eval-results}"):
        assert token in tex


# Assemble examples at runtime so the test sources are themselves exportable.
_HOME = "/".join(("", "Users", "fixture", "project"))
_OTHER_HOME = "/".join(("", "home", "fixture", "project"))
_WINDOWS = "\\".join(("C:", "Users", "fixture", "project"))
_TEMP = "/".join(("", "private", "var", "folders", "xx", "yy", "T", "project"))
_TOKEN = "-".join(("sk", "live", "fixture0123456789"))
_DOCS = (
    "formal-semantics", "backend-semantics", "audit-catalog",
    "openshell-prover-analysis",
)
_DENIED_FILES = (
    ".git/config", ".git/objects/data", "STATE.md", "CLAUDE.md", "notes/a",
    "runs/a", "targets/a", ".venv/lib/a", "__pycache__/module.pyc",
    ".pytest_cache/a", "oracle/pocs/example.py", "tests/oracle/pocs/example.py",
    "src/sandbox_verify/oracle/pocs/data", "src/sandbox_verify/__pycache__/copy",
    "tests/.git", "tests/.gitmodules", "tests/notes/draft", "tests/STATE.md",
    "tests/CLAUDE.md", "tests/.pytest_cache/data", "tests/Targets/a",
)


def _write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


@pytest.fixture
def source(tmp_path):
    source = tmp_path / "input"
    _write(source / "pyproject.toml", "[project]\n")
    _write(source / "src/sandbox_verify/code.py", "VALUE = 1\n")
    _write(source / "tests/unit/test_code.py", "def test_code():\n    assert True\n")
    for title in _DOCS:
        _write(source / f"docs/{title}.md", "# Specification\n")
    _write(source / "targets-manifest.json", json.dumps({
        "revision": "f" * 40, "upstream": "https://example.org/project",
        "locations": [_HOME, _OTHER_HOME, _WINDOWS, _TEMP, "/opt/project", _HOME],
        "nested": {_HOME: {"checkout": _HOME}},
    }))
    for name in _DENIED_FILES:
        _write(source / name, "private fixture")
    _write(source / "docs/internal.md", "private fixture")
    _write(source / "other.py", "private fixture")
    return source


def test_allowlist_and_parameterized_pins(source, tmp_path):
    out = tmp_path / "output"
    manifest = export_artifact(source, out)
    expected = {
        "pyproject.toml", "src/sandbox_verify/code.py", "tests/unit/test_code.py",
        "targets-manifest.json", *(f"docs/{title}.md" for title in _DOCS),
    }
    assert [f.path for f in manifest.export_files] == sorted(expected)
    assert manifest.passed and manifest.excluded_count > 0
    assert not manifest.hygiene_findings and not HygieneScanner().scan(out)
    assert {p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file()} == (
        expected | {"export-manifest.json"}
    )
    for f in manifest.export_files:
        payload = (out / f.path).read_bytes()
        assert f.size_bytes == len(payload)
        assert f.sha256 == hashlib.sha256(payload).hexdigest()
        assert b"private fixture" not in payload
    pins = json.loads((out / "targets-manifest.json").read_bytes())
    assert pins["revision"] == "f" * 40 and pins["upstream"] == "https://example.org/project"
    assert pins["locations"][0] == pins["locations"][-1]
    assert len(set(pins["locations"])) == 5
    assert all(location.startswith("${LOCAL_PATH_") for location in pins["locations"])
    assert pins["nested"][pins["locations"][0]]["checkout"] == pins["locations"][0]
    assert json.loads((out / "export-manifest.json").read_bytes()) == manifest.to_dict()
    assert _HOME in (source / "targets-manifest.json").read_text(encoding="utf-8")


def test_hard_denials_override_recursive_allowlist(source, tmp_path):
    out = tmp_path / "copy"
    manifest = export_artifact(source, out, allowlist=("**", *_DENIED_FILES))
    assert manifest.passed
    assert (out / "other.py").is_file()
    for name in _DENIED_FILES:
        assert not (out / name).exists()


def test_bad_pins_are_withheld_and_reported(source, tmp_path):
    out, archive = tmp_path / "output", tmp_path / "package.tar.gz"
    _write(source / "targets-manifest.json", "invalid " + _HOME)
    manifest = export_artifact(source, out, tarball=archive)
    assert not manifest.passed and not archive.exists()
    assert [f.kind for f in manifest.hygiene_findings] == ["invalid_manifest"]
    assert not (out / "targets-manifest.json").exists()
    assert not HygieneScanner().scan(out)


@pytest.mark.parametrize(("payload", "category"), [
    (_HOME, "machine_path"), (_OTHER_HOME, "machine_path"),
    (_TEMP, "machine_path"), (_WINDOWS, "machine_path"),
    (json.dumps(_WINDOWS), "machine_path"),
    (_TOKEN, "secret"), ("AK" + "IA" + "X" * 16, "secret"),
    ("BEGIN " + "PRIVATE KEY", "secret"),
    ("Restricted-42", "forbidden_identifier"),
    ("gitdir" + ": meta", "git_metadata"),
], ids=["mac", "linux", "temporary", "windows", "escaped", "token", "access-key",
        "key-header", "identifier", "git-pointer"])
def test_hygiene_reports_kind_and_line_only(tmp_path, payload, category):
    _write(tmp_path / "sample.txt", "first line\n" + payload)
    scanner = HygieneScanner([r"(?i)restricted-\d+"])
    finding, = scanner.scan(tmp_path)
    assert (finding.path, finding.kind, finding.line) == ("sample.txt", category, 2)
    assert payload not in repr(finding)


def test_symlink_and_metadata_refused(source, tmp_path):
    outside = tmp_path / "outside"
    _write(outside / "data", "excluded")
    (source / "tests/link").symlink_to(outside, target_is_directory=True)
    (source / "tests/file").symlink_to(outside / "data")
    (source / "tests/broken").symlink_to(outside / "missing")
    scanner = HygieneScanner()
    issues = scanner.scan(source / "tests")
    assert any(f.kind == "git_metadata" for f in issues)
    assert sum(f.kind == "symlink" for f in issues) == 3
    out = tmp_path / "output"
    archive = tmp_path / "output.tar.gz"
    manifest = export_artifact(source, out, tarball=archive)
    assert not manifest.passed and not archive.exists()
    assert [(f.path, f.kind) for f in manifest.hygiene_findings] == [
        ("tests/broken", "symlink"), ("tests/file", "symlink"), ("tests/link", "symlink"),
    ]
    assert not any(p.is_symlink() for p in out.rglob("*"))
    assert not scanner.scan(out)


def test_withhold_unscannable_files_and_sensitive_names(source, tmp_path):
    (source / "tests/raw").write_bytes(b"\xff\x00")
    _write(source / "tests/hidden-17.py", "content")
    _write(source / "tests/signature", _TOKEN)
    out = tmp_path / "output"
    manifest = export_artifact(source, out, deny_patterns=[r"hidden-\d+"])
    assert not manifest.passed
    assert {f.kind for f in manifest.hygiene_findings} == {
        "non_text", "forbidden_identifier", "secret",
    }
    assert "hidden-17" not in manifest.to_json() and _TOKEN not in manifest.to_json()
    assert not (out / "tests/signature").exists()
    assert not (out / "tests/hidden-17.py").exists()
    assert not (out / "tests/raw").exists()


def test_path_rewriting_is_explicit_outside_manifest(source, tmp_path):
    text = "\n".join((_HOME, _OTHER_HOME, _WINDOWS, _TEMP))
    _write(source / "tests/unit/paths.txt", text)
    assert not export_artifact(source, tmp_path / "raw").passed
    out = tmp_path / "sanitized"
    assert export_artifact(source, out, sanitize_paths=True).passed
    assert not HygieneScanner().scan(out)
    assert (out / "tests/unit/paths.txt").read_text(encoding="utf-8").count("project") == 4


def test_default_export_preserves_own_sources(tmp_path):
    checkout = Path(__file__).resolve().parents[1]
    package = Path("src/sandbox_verify/artifact")
    modules = ("__init__.py", "hardening_study.py", "exporter.py", "cli.py")
    files = [package / name for name in modules]
    files.append(Path("tests/test_artifact.py"))
    source, out = tmp_path / "source", tmp_path / "out"
    for name in files:
        _write(source / name, (checkout / name).read_text(encoding="utf-8"))
    manifest = export_artifact(source, out)
    assert manifest.passed, manifest.hygiene_findings
    for name in files:
        assert (out / name).read_bytes() == (checkout / name).read_bytes()


def test_export_authorized_snapshot(tmp_path):
    # Keep the live checkout test confined to the study's review scope.
    modules = {
        "eval": ("corpus", "complexity", "parser_bench", "tables", "cli"),
        "harden": (
            "sbpl_hardener", "bwrap_hardener", "landlock_hardener", "diagnostics", "metrics",
        ),
        "extractors": ("ast_types", "sbpl_parser", "bwrap_parser", "landlock_extractor"),
        "completeness": ("residuals", "quotient", "bounds"),
        "artifact": ("__init__", "cli", "exporter", "hardening_study"),
    }
    scope = [f"src/sandbox_verify/{package}/{name}.py"
             for package, names in modules.items() for name in names]
    scope.append("tests/test_artifact.py")
    out = tmp_path / "snapshot"
    manifest = export_artifact(
        Path(__file__).resolve().parents[1], out, allowlist=scope, sanitize_paths=True,
        tarball=tmp_path / "snapshot.tar.gz",
    )
    assert manifest.passed, manifest.hygiene_findings
    assert [f.path for f in manifest.export_files] == sorted(scope)
    assert not HygieneScanner().scan(out)


def test_deterministic_tarball(source, tmp_path):
    first, second = tmp_path / "first.tar.gz", tmp_path / "second.tar.gz"
    original = export_artifact(source, tmp_path / "first", tarball=first)
    (source / "pyproject.toml").touch()
    repeated = export_artifact(source, tmp_path / "second", tarball=second)
    assert original == repeated and original.passed
    digest = hashlib.sha256(first.read_bytes()).digest()
    assert digest == hashlib.sha256(second.read_bytes()).digest()
    assert first.read_bytes()[4:8] == bytes(4)
    with tarfile.open(first, "r:gz") as archive:
        assert archive.getnames() == [f.path for f in original.export_files]
        for member, entry in zip(archive, original.export_files, strict=True):
            assert member.isfile() and member.mtime == member.uid == member.gid == 0
            assert member.uname == member.gname == ""
            assert hashlib.sha256(archive.extractfile(member).read()).hexdigest() == entry.sha256


def test_never_export_over_preexisting_content(source, tmp_path):
    out = tmp_path / "output"
    _write(out / "stale", "kept")
    with pytest.raises(ValueError):
        export_artifact(source, out)
    link = tmp_path / "link"
    link.symlink_to(out, target_is_directory=True)
    with pytest.raises(ValueError):
        export_artifact(source, link)
    assert (out / "stale").read_text(encoding="utf-8") == "kept"


def _cli(monkeypatch, *args):
    monkeypatch.setattr(sys, "argv", ["artifact", *map(str, args)])
    with pytest.raises(SystemExit) as status:
        runpy.run_module("sandbox_verify.artifact.cli", run_name="__main__")
    return status.value.code


def test_cli_study(tmp_path, monkeypatch):
    out = tmp_path / "study"
    assert _cli(monkeypatch, "study", "--out-dir", out) == 0
    data = json.loads((out / "hardening-study.json").read_bytes())
    assert len(data["rows"]) == 75
    table = tables.EvaluationReport(hardening=tuple(
        tables.HardeningMetricRow(r["benchmark_id"], r["backend"], r["rules_changed"],
                                  r["wall_clock_ms"]) for r in data["rows"]
    ))
    assert (out / "hardening-table.md").read_text(encoding="utf-8") == tables.render_markdown(table)
    assert (out / "hardening-table.tex").read_text(encoding="utf-8") == tables.render_latex(table)


def test_cli_export(source, tmp_path, monkeypatch):
    out, archive = tmp_path / "export", tmp_path / "bundle.tar.gz"
    args = ("export", "--source", source, "--deny-pattern", "first_marker",
            "--deny-pattern", "second_marker")
    assert _cli(monkeypatch, *args, "--out-dir", out, "--tarball", archive, "--strict") == 0
    assert json.loads((out / "export-manifest.json").read_bytes())["passed"]
    assert archive.is_file()
    _write(source / "tests/contaminated", "first_marker\nsecond_marker")
    for flags, expected in ((["--strict"], 1), ([], 1), (["--allow-findings"], 0)):
        dest = tmp_path / ("findings-" + (flags[0] if flags else "default"))
        assert _cli(monkeypatch, *args, "--out-dir", dest, *flags) == expected
        data = json.loads((dest / "export-manifest.json").read_bytes())
        assert not data["passed"]
        assert [item["line"] for item in data["hygiene_findings"]] == [1, 2]
