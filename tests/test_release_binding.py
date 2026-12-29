"""Content-addressed release binding: the AUD-20 digest and the O-6 inventory.

A commit hash cannot identify a severed snapshot or a history-free review
archive, so the release identity here is the content itself. These tests fix
three properties of that identity. It does not depend on where the tree sits or
on what private material sits beside it. It does change whenever a released
byte, name or pin changes. And the pinned target manifest contributes only its
path-scrubbed form, so one checkout location cannot answer for another.

Fixture host paths are assembled at runtime, so this module is itself
exportable under the inventory it checks.
"""

from __future__ import annotations

import hashlib
import json
import platform
import re
import tarfile
from dataclasses import replace
from pathlib import Path

import pytest

from sandbox_verify.artifact.exporter import (
    DEFAULT_ALLOWLIST,
    WITHHELD_FROM_RELEASE,
    HygieneScanner,
    export_anonymous_artifact,
)
from sandbox_verify.artifact.release_digest import (
    SCHEMA_VERSION,
    SHORT_DIGEST_LENGTH,
    EnvironmentFingerprint,
    SourceTreeDigest,
    TreeFileEntry,
    compute_source_tree_digest,
    verify_source_tree_digest,
)
from sandbox_verify.exhibits.cli import main as exhibits_main
from sandbox_verify.exhibits.latex_builder import render_exhibits
from sandbox_verify.exhibits.ledger import load_bundle
from sandbox_verify.oracle.schema import OracleResult, StepOutcome
from sandbox_verify.scale import S1Row, S2Row, S3Row

_REPO = Path(__file__).resolve().parents[1]
# Assembled at runtime: a literal host path would make this module unreleasable.
_HOME = "/".join(("", "Users", "fixture", "checkout"))
_OTHER_HOME = "/".join(("", "home", "fixture", "checkout"))
_PINNED = "targets-manifest.json"
_EXHIBIT_PAYLOADS = 13

# Files the default inventory publishes, with their fixture contents.
_RELEASED = {
    "pyproject.toml": '[project]\nname = "fixture"\n',
    "src/sandbox_verify/__init__.py": "VERSION = 1\n",
    "src/sandbox_verify/artifact/exporter.py": "ALLOWED = ()\n",
    "tests/unit/test_unit.py": "def test_unit():\n    assert True\n",
    "tests/test_artifact.py": "def test_artifact():\n    assert True\n",
    "docs/formal-semantics.md": "# Semantics\n",
    "docs/audit/wave4-soundness-audit.md": "# Audit\n",
}
# Private neighbours that must never reach a release or perturb its identity.
_PRIVATE = (
    "STATE.md", "CLAUDE.md", "notes/plan.md", "runs/latest.json",
    "docs/audit/findings-deep-audit.md", "targets/upstream/vendored.py",
    "src/sandbox_verify/oracle/pocs/escape.py", "__pycache__/cached.pyc",
    ".pytest_cache/v/results", ".venv/lib/site.py", ".git/config",
    ".git/objects/pack/data",
)
# Present in the tree, reviewed, and deliberately outside the default scope.
_UNLISTED = ("docs/internal.md", "other.py", "tests/test_e2e_discovery.py")


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _manifest_text(location: str) -> str:
    """Pins plus the local checkout locations the export parameterizes away."""
    return json.dumps({
        "revision": "f" * 40,
        "upstream": "https://example.org/project",
        "locations": [location, "/opt/project", location],
        "nested": {location: {"checkout": location}},
    }, indent=2)


def _tree(root: Path, *, private: bool = False, location: str = _HOME,
          manifest: str | None = None) -> Path:
    for name, text in _RELEASED.items():
        _write(root / name, text)
    _write(root / _PINNED, _manifest_text(location) if manifest is None else manifest)
    for name in _UNLISTED:
        _write(root / name, "unreviewed draft\n")
    if private:
        for name in _PRIVATE:
            _write(root / name, "private fixture\n")
        _write(root / "tests/.git", "gitdir" + ": elsewhere\n")
    return root


@pytest.fixture
def tree(tmp_path):
    return _tree(tmp_path / "plain")


# --- location and history independence ------------------------------------


def test_identical_digest_with_and_without_private_neighbours(tmp_path):
    clean = _tree(tmp_path / "clean")
    noisy = _tree(tmp_path / "deeply/nested/severed-snapshot", private=True)
    first, second = compute_source_tree_digest(clean), compute_source_tree_digest(noisy)
    assert first.aggregate_sha256 == second.aggregate_sha256
    assert first.entries == second.entries
    assert first.file_count == second.file_count == len(_RELEASED) + 1
    assert first.total_bytes == second.total_bytes
    assert verify_source_tree_digest(noisy, first.aggregate_sha256) == (True, "")
    assert (noisy / ".git/config").is_file() and not (clean / ".git").exists()


def test_selection_excludes_private_and_unlisted_paths(tmp_path):
    digest = compute_source_tree_digest(_tree(tmp_path / "source", private=True))
    selected = {entry.rel_path for entry in digest.entries}
    assert selected == set(_RELEASED) | {_PINNED}
    assert selected.isdisjoint(_PRIVATE) and selected.isdisjoint(_UNLISTED)
    assert not any(part.startswith(".git") for name in selected for part in name.split("/"))


def test_digest_survives_an_archive_round_trip(tmp_path):
    source = _tree(tmp_path / "source", private=True)
    out, archive = tmp_path / "export", tmp_path / "release.tar.gz"
    manifest = export_anonymous_artifact(source, out, tarball=archive)
    assert manifest.passed
    unpacked = tmp_path / "unpacked"
    unpacked.mkdir()
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(unpacked, filter="data")
    assert compute_source_tree_digest(unpacked).aggregate_sha256 == manifest.aggregate_tree_sha256
    assert verify_source_tree_digest(unpacked, manifest.aggregate_tree_sha256) == (True, "")


def test_links_inside_the_tree_are_never_hashed(tmp_path):
    source = _tree(tmp_path / "source")
    before = compute_source_tree_digest(source)
    (source / "src/sandbox_verify/link.py").symlink_to(source / "pyproject.toml")
    assert compute_source_tree_digest(source) == before


def test_symlinked_root_is_refused(tmp_path, tree):
    link = tmp_path / "link"
    link.symlink_to(tree, target_is_directory=True)
    with pytest.raises(ValueError, match="source directory"):
        compute_source_tree_digest(link)


# --- tamper sensitivity ----------------------------------------------------


@pytest.mark.parametrize("name", sorted(_RELEASED))
def test_one_byte_change_breaks_the_binding(tmp_path, name):
    source = _tree(tmp_path / "source")
    original = compute_source_tree_digest(source)
    target = source / name
    target.write_bytes(target.read_bytes() + b" ")
    changed = compute_source_tree_digest(source)
    assert changed.aggregate_sha256 != original.aggregate_sha256
    assert changed.total_bytes == original.total_bytes + 1
    accepted, reason = verify_source_tree_digest(source, original.aggregate_sha256)
    assert not accepted and "mismatch" in reason
    assert name not in reason and str(source) not in reason
    assert verify_source_tree_digest(source, changed.aggregate_sha256) == (True, "")


def test_equal_length_edit_changes_the_digest(tmp_path):
    source = _tree(tmp_path / "source")
    before = compute_source_tree_digest(source)
    _write(source / "src/sandbox_verify/__init__.py", "VERSION = 2\n")
    after = compute_source_tree_digest(source)
    assert after.total_bytes == before.total_bytes and after.file_count == before.file_count
    assert after.aggregate_sha256 != before.aggregate_sha256


def test_renaming_a_released_file_changes_the_digest(tmp_path):
    source = _tree(tmp_path / "source")
    before = compute_source_tree_digest(source)
    (source / "tests/unit/test_unit.py").rename(source / "tests/unit/test_renamed.py")
    after = compute_source_tree_digest(source)
    assert (after.file_count, after.total_bytes) == (before.file_count, before.total_bytes)
    assert sorted(e.sha256 for e in after.entries) == sorted(e.sha256 for e in before.entries)
    assert after.aggregate_sha256 != before.aggregate_sha256


def test_adding_and_removing_released_files_changes_the_digest(tmp_path):
    source = _tree(tmp_path / "source")
    before = compute_source_tree_digest(source)
    extra = source / "src/sandbox_verify/extra.py"
    _write(extra, "EXTRA = 1\n")
    grown = compute_source_tree_digest(source)
    assert grown.file_count == before.file_count + 1
    assert grown.aggregate_sha256 != before.aggregate_sha256
    extra.unlink()
    assert compute_source_tree_digest(source).aggregate_sha256 == before.aggregate_sha256


def test_unreleased_additions_do_not_change_the_digest(tmp_path):
    source = _tree(tmp_path / "source")
    before = compute_source_tree_digest(source)
    for name in (*_PRIVATE, *_UNLISTED, "docs/draft-appendix.md"):
        _write(source / name, "private fixture\n")
    assert compute_source_tree_digest(source).aggregate_sha256 == before.aggregate_sha256


@pytest.mark.parametrize("expected", ["", "0" * 63, "0" * 65, "g" * 64, "not-a-digest", 0, None])
def test_verify_requires_a_well_formed_digest(tree, expected):
    accepted, reason = verify_source_tree_digest(tree, expected)
    assert not accepted and "hexadecimal" in reason


def test_verify_accepts_an_upper_case_expectation(tree):
    digest = compute_source_tree_digest(tree)
    assert verify_source_tree_digest(tree, digest.aggregate_sha256.upper()) == (True, "")
    assert verify_source_tree_digest(tree, f" {digest.aggregate_sha256} ") == (True, "")


def test_verify_reports_an_unreadable_tree_without_naming_it(tmp_path):
    missing = tmp_path / "absent-checkout"
    accepted, reason = verify_source_tree_digest(missing, "0" * 64)
    assert not accepted and "source tree" in reason
    assert str(missing) not in reason and "absent-checkout" not in reason


# --- the scrubbed manifest -------------------------------------------------


def test_scrubbed_manifest_makes_local_paths_irrelevant(tmp_path):
    first = _tree(tmp_path / "one", location=_HOME)
    second = _tree(tmp_path / "two", location=_OTHER_HOME)
    assert (first / _PINNED).read_bytes() != (second / _PINNED).read_bytes()
    a, b = compute_source_tree_digest(first), compute_source_tree_digest(second)
    assert a.targets_manifest_sha256 == b.targets_manifest_sha256
    assert a.aggregate_sha256 == b.aggregate_sha256


def test_unscrubbed_manifest_digests_disagree(tmp_path):
    first = _tree(tmp_path / "one", location=_HOME)
    second = _tree(tmp_path / "two", location=_OTHER_HOME)
    a = compute_source_tree_digest(first, sanitize_manifest=False)
    b = compute_source_tree_digest(second, sanitize_manifest=False)
    assert a.targets_manifest_sha256 != b.targets_manifest_sha256
    assert a.aggregate_sha256 != b.aggregate_sha256
    assert a.aggregate_sha256 != compute_source_tree_digest(first).aggregate_sha256


def test_manifest_pins_still_bind(tmp_path):
    first = _tree(tmp_path / "one")
    second = _tree(tmp_path / "two", manifest=_manifest_text(_HOME).replace("f" * 40, "e" * 40))
    a, b = compute_source_tree_digest(first), compute_source_tree_digest(second)
    assert a.targets_manifest_sha256 != b.targets_manifest_sha256
    assert a.aggregate_sha256 != b.aggregate_sha256


def test_unparseable_manifest_keeps_its_literal_bytes(tmp_path):
    source = _tree(tmp_path / "source", manifest="not json " + _HOME)
    digest = compute_source_tree_digest(source)
    literal = hashlib.sha256((source / _PINNED).read_bytes()).hexdigest()
    assert digest.targets_manifest_sha256 == literal
    manifest = export_anonymous_artifact(source, tmp_path / "out")
    assert not manifest.passed
    assert [f.kind for f in manifest.hygiene_findings] == ["invalid_manifest"]
    assert manifest.aggregate_tree_sha256 == digest.aggregate_sha256
    assert _HOME not in manifest.to_json()


def test_absent_manifest_leaves_the_pin_empty(tmp_path):
    source = _tree(tmp_path / "source")
    (source / _PINNED).unlink()
    digest = compute_source_tree_digest(source)
    assert digest.targets_manifest_sha256 is None
    assert digest.file_count == len(_RELEASED)


# --- the published record --------------------------------------------------


def test_entries_are_sorted_and_folded_as_published(tree):
    digest = compute_source_tree_digest(tree)
    names = [entry.rel_path for entry in digest.entries]
    assert names == sorted(names)
    folded = "\n".join(f"{e.sha256}  {e.size_bytes}  {e.rel_path}" for e in digest.entries)
    assert digest.aggregate_sha256 == hashlib.sha256(folded.encode("utf-8")).hexdigest()
    assert digest.total_bytes == sum(entry.size_bytes for entry in digest.entries)
    assert digest.short_digest == digest.aggregate_sha256[:SHORT_DIGEST_LENGTH]
    assert digest.schema_version == SCHEMA_VERSION
    for entry in digest.entries:
        if entry.rel_path == _PINNED:
            continue
        payload = (tree / entry.rel_path).read_bytes()
        assert (entry.size_bytes, entry.sha256) == (
            len(payload), hashlib.sha256(payload).hexdigest())


def test_entry_records_are_the_folded_lines():
    entry = TreeFileEntry("a/b.py", 3, "0" * 64)
    assert entry.line == "0" * 64 + "  3  a/b.py"
    assert TreeFileEntry.from_dict(entry.to_dict()) == entry


@pytest.mark.parametrize("path", ["../escape", "/absolute", "a//b", "a/./b", "", "a/b/"])
def test_entry_records_reject_unusable_paths(path):
    with pytest.raises(ValueError, match="relative POSIX path"):
        TreeFileEntry.from_dict({"rel_path": path, "size_bytes": 1, "sha256": "0" * 64})


def test_round_trip_through_json(tree):
    digest = compute_source_tree_digest(tree)
    assert SourceTreeDigest.from_dict(json.loads(digest.to_json())) == digest
    summary = digest.summary()
    assert "entries" not in summary and summary["short_digest"] == digest.short_digest
    assert json.loads(json.dumps(summary)) == summary
    assert SourceTreeDigest.from_dict(summary).entries == ()


@pytest.mark.parametrize("damage", [
    lambda d: d.update(aggregate_sha256="0" * 64),
    lambda d: d.update(aggregate_sha256="nope"),
    lambda d: d.update(file_count=d["file_count"] + 1),
    lambda d: d.update(file_count=-1),
    lambda d: d.update(total_bytes=d["total_bytes"] + 1),
    lambda d: d["entries"].pop(),
    lambda d: d["entries"][0].update(rel_path="elsewhere.py"),
    lambda d: d["entries"][0].update(sha256="zz"),
    lambda d: d.update(environment={}),
    lambda d: d.update(targets_manifest_sha256="short"),
], ids=["aggregate", "malformed", "count", "negative", "bytes", "dropped", "renamed",
        "file-digest", "environment", "pin"])
def test_tampered_digest_documents_are_rejected(tree, damage):
    data = compute_source_tree_digest(tree).to_dict()
    damage(data)
    with pytest.raises(ValueError):
        SourceTreeDigest.from_dict(data)


def test_environment_fingerprint_is_published_without_host_detail(tree):
    digest = compute_source_tree_digest(tree)
    environment = digest.environment
    assert environment.python_version == platform.python_version()
    body = json.dumps(digest.summary(), sort_keys=True).encode()
    assert HygieneScanner().scan_file("binding.json", body) == []
    for value in environment.to_dict().values():
        assert value is None or re.fullmatch(r"[0-9A-Za-z][0-9A-Za-z.+_-]*", value)
    assert EnvironmentFingerprint.from_dict(environment.to_dict()) == environment


def test_a_rejected_version_string_is_dropped_not_echoed():
    environment = EnvironmentFingerprint.from_dict({
        "python_version": "3.13.1", "z3_version": "/".join(("", "Users", "x", "z3")),
        "pytest_version": None,
    })
    assert environment == EnvironmentFingerprint("3.13.1", None, None)
    with pytest.raises(ValueError, match="interpreter version"):
        EnvironmentFingerprint.from_dict({"python_version": None})


def test_the_aggregate_ignores_the_environment(tree, monkeypatch):
    digest = compute_source_tree_digest(tree)
    monkeypatch.setattr(EnvironmentFingerprint, "capture",
                        classmethod(lambda cls: cls("9.9.9", None, None)))
    other = compute_source_tree_digest(tree)
    assert other.environment == EnvironmentFingerprint("9.9.9", None, None)
    assert other.aggregate_sha256 == digest.aggregate_sha256
    assert other.entries == digest.entries


def test_an_explicit_allowlist_narrows_the_selection(tree):
    narrow = compute_source_tree_digest(tree, allowlist=("pyproject.toml",))
    assert [entry.rel_path for entry in narrow.entries] == ["pyproject.toml"]
    assert narrow.targets_manifest_sha256 is None
    everything = compute_source_tree_digest(tree, allowlist=("**",))
    wide = {entry.rel_path for entry in everything.entries}
    assert set(_UNLISTED) <= wide
    assert len(wide) > narrow.file_count


# --- O-6: the reconciled anonymous inventory -------------------------------


def test_default_inventory_names_the_public_documents():
    assert {
        "docs/formal-semantics.md", "docs/backend-semantics.md", "docs/audit-catalog.md",
        "docs/openshell-prover-analysis.md", "docs/formal-verification-summary.md",
        "docs/wave4-adversarial-audit.md", "docs/paper-backbone.md",
        "docs/audit/wave4-soundness-audit.md",
    } <= set(DEFAULT_ALLOWLIST)
    assert "tests/test_release_binding.py" in DEFAULT_ALLOWLIST
    assert set(WITHHELD_FROM_RELEASE).isdisjoint(DEFAULT_ALLOWLIST)
    assert all(reason and isinstance(reason, str) for reason in WITHHELD_FROM_RELEASE.values())
    assert len(set(DEFAULT_ALLOWLIST)) == len(DEFAULT_ALLOWLIST)


def test_repository_export_records_the_matching_tree_digest(tmp_path):
    digest = compute_source_tree_digest(_REPO)
    archives = []
    for tag in ("first", "second"):
        out, archive = tmp_path / tag, tmp_path / f"{tag}.tar.gz"
        manifest = export_anonymous_artifact(_REPO, out, tarball=archive)
        assert manifest.passed and manifest.hygiene_findings == ()
        assert HygieneScanner().scan(out) == ()
        assert manifest.aggregate_tree_sha256 == digest.aggregate_sha256
        assert manifest.environment == digest.environment
        assert {(f.path, f.sha256) for f in manifest.export_files} == {
            (e.rel_path, e.sha256) for e in digest.entries}
        archives.append(hashlib.sha256(archive.read_bytes()).hexdigest())
    assert archives[0] == archives[1]


def test_repository_export_withholds_the_recorded_private_paths(tmp_path):
    out = tmp_path / "export"
    manifest = export_anonymous_artifact(_REPO, out)
    names = {f.path for f in manifest.export_files}
    assert manifest.passed and manifest.excluded_count > 0
    assert names.isdisjoint(WITHHELD_FROM_RELEASE)
    assert not any(name.startswith(("notes/", "runs/", "targets/", "evidence/", ".git"))
                   for name in names)
    assert not any("/oracle/pocs/" in f"/{name}/" for name in names)
    assert not any(name.casefold() in ("state.md", "claude.md") for name in names)
    assert {"docs/audit/wave4-soundness-audit.md", "docs/paper-backbone.md",
            "src/sandbox_verify/artifact/release_digest.py"} <= names
    copied = {p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file()}
    assert copied == names | {"export-manifest.json"}


def test_export_manifest_file_carries_the_binding(tmp_path):
    source = _tree(tmp_path / "source", private=True)
    out = tmp_path / "out"
    manifest = export_anonymous_artifact(source, out)
    body = json.loads((out / "export-manifest.json").read_bytes())
    assert body == manifest.to_dict() and body["passed"]
    assert body["aggregate_tree_sha256"] == compute_source_tree_digest(source).aggregate_sha256
    assert body["environment"]["python_version"] == platform.python_version()
    assert HygieneScanner().scan(out) == ()
    # The export directory is a different location holding the same content.
    assert verify_source_tree_digest(out, body["aggregate_tree_sha256"]) == (True, "")


def test_export_digest_follows_an_explicit_allowlist(tmp_path):
    source = _tree(tmp_path / "source", private=True)
    scope = ("pyproject.toml", "src/sandbox_verify/**")
    manifest = export_anonymous_artifact(source, tmp_path / "out", allowlist=scope)
    assert manifest.passed
    assert manifest.aggregate_tree_sha256 == compute_source_tree_digest(
        source, allowlist=scope).aggregate_sha256
    assert manifest.aggregate_tree_sha256 != compute_source_tree_digest(source).aggregate_sha256


# --- O-5: the binding carried into the paper exhibits ----------------------


def _result(case: str, backend: str) -> dict:
    snapshot = {"workspace": {"kind": "dir"}}
    return OracleResult(
        case, backend, "live", "Darwin" if backend == "sbpl" else "Linux",
        ["synthetic", backend], 0, [StepOutcome(i, "stat", True) for i in range(2)],
        snapshot, snapshot, "private diagnostic", "", 0.5,
    ).to_dict()


@pytest.fixture
def reports():
    case = dict(
        finding_id="A-1", agent="synthetic", backend="sbpl", property_checked="P1",
        d_sel=3, raw_status="sat", raw_min_k=1, raw_solve_ms=1.25, hardened_status="unsat",
        hardened_non_vacuous_sat=True, smt_verify_cross_check_status="CERTIFIED",
    )
    return {
        "macos_live": {"mode": "live", "summary": {"total": 2}, "results": [
            _result("sample_before", "sbpl"), _result("sample_after", "sbpl")]},
        "linux_live": {"mode": "live", "summary": {"total": 1}, "results": [
            _result("control", "bwrap")]},
        "e2e_report": {"cases": [case], "summary": {"negative_control_ids": []}},
        "scale_report": {
            "s1": [S1Row("sbpl", "raw", 1, "sat", 1.0, "sat", 2.0, 2.0,
                         1, 2, 3, 4, 5, 6, [], []).to_dict()],
            "s2": [S2Row("bwrap", 5, 1, "sat", 2.5, 1.25, 0.1, 0.2, 3, 2).to_dict()],
            "s3": [S3Row("sbpl", "raw", 1, 4, 2, 2, 5, 3, 0.4, "sat", "sat",
                         2.0, 1.0, 2.0, [], []).to_dict()],
        },
        "hardening_study": {"rows": [
            dict(backend=backend, benchmark_id="1", scenario="isolated", rule_count_before=4,
                 rule_count_after=6, benign_ops_allowed_before=2, false_block_rate=0.5,
                 protected_ops_total=2, protected_ops_blocked_before=1,
                 protected_ops_blocked_after=2)
            for backend in ("sbpl", "bwrap", "landlock")]},
    }


def _save(root: Path, reports: dict) -> dict:
    root.mkdir(parents=True, exist_ok=True)
    paths = {}
    for key, report in reports.items():
        paths[key] = root / f"{key}.json"
        paths[key].write_text(json.dumps(report), encoding="utf-8")
    return paths


def _args(paths: dict, out: Path) -> list[str]:
    args = ["--out-dir", str(out)]
    for key, path in paths.items():
        args.extend([f"--{key.replace('_', '-')}", str(path)])
    return args


def test_exhibits_bind_the_source_tree_digest(tmp_path, reports, capsys):
    source = _tree(tmp_path / "source", private=True)
    out = tmp_path / "exhibits"
    paths = _save(tmp_path / "reports", reports)
    assert exhibits_main([*_args(paths, out), "--source-root", str(source)]) == 0
    digest = compute_source_tree_digest(source)
    manifest = json.loads((out / "exhibits-manifest.json").read_bytes())
    assert manifest["source_tree_sha256"] == digest.aggregate_sha256
    assert manifest["source_tree_short"] == digest.short_digest
    assert manifest["source_tree_file_count"] == digest.file_count
    assert manifest["environment"] == digest.environment.to_dict()
    macros = (out / "paper-macros.tex").read_text(encoding="utf-8")
    assert r"\newcommand{\SourceTreeDigestShort}{%s}" % digest.short_digest in macros
    assert r"\newcommand{\SourceTreeFileCount}{%d}" % digest.file_count in macros
    assert HygieneScanner().scan(out) == () and len(list(out.iterdir())) == _EXHIBIT_PAYLOADS
    assert f"source tree {digest.short_digest} over {digest.file_count} files" in (
        capsys.readouterr().out)
    assert str(source) not in macros


def test_exhibits_without_a_source_root_say_unpinned(tmp_path, reports):
    out = tmp_path / "exhibits"
    assert exhibits_main(_args(_save(tmp_path / "reports", reports), out)) == 0
    manifest = json.loads((out / "exhibits-manifest.json").read_bytes())
    assert manifest["source_tree_sha256"] is None and manifest["environment"] is None
    assert manifest["source_tree_short"] == "unpinned"
    assert manifest["source_tree_file_count"] is None
    macros = (out / "paper-macros.tex").read_text(encoding="utf-8")
    assert r"\newcommand{\SourceTreeDigestShort}{unpinned}" in macros
    assert r"\newcommand{\SourceTreeFileCount}{unpinned}" in macros
    assert HygieneScanner().scan(out) == ()


def test_exhibits_are_withheld_when_the_source_root_is_unreadable(tmp_path, reports, capsys):
    out, missing = tmp_path / "exhibits", tmp_path / "absent-checkout"
    paths = _save(tmp_path / "reports", reports)
    assert exhibits_main([*_args(paths, out), "--source-root", str(missing)]) == 1
    assert not out.exists()
    error = capsys.readouterr().err
    assert "failed" in error and str(missing) not in error


@pytest.mark.parametrize("binding", [
    "not a mapping", {}, {"aggregate_sha256": "0" * 64}, 7,
], ids=["string", "empty", "partial", "number"])
def test_hand_built_bindings_are_rejected(tmp_path, reports, binding):
    paths = _save(tmp_path / "reports", reports)
    with pytest.raises(ValueError):
        load_bundle(**paths, source_tree_digest=binding)


def test_render_rejects_a_bundle_with_a_malformed_binding(tmp_path, reports):
    data = load_bundle(**_save(tmp_path / "reports", reports))
    assert data.source_tree_digest is None and data.source_tree_short == "unpinned"
    with pytest.raises(ValueError):
        render_exhibits(replace(data, source_tree_digest={"aggregate_sha256": "}{"}))


def test_render_accepts_a_full_digest_and_publishes_only_its_summary(tmp_path, reports):
    digest = compute_source_tree_digest(_tree(tmp_path / "source"))
    data = load_bundle(**_save(tmp_path / "reports", reports),
                       source_tree_digest=digest.to_dict())
    assert data.source_tree_digest == digest.summary()
    files, manifest = render_exhibits(data)
    assert manifest.source_tree_sha256 == digest.aggregate_sha256
    assert len(files) == _EXHIBIT_PAYLOADS
    assert digest.short_digest.encode() in files["paper-macros.tex"]
    assert b"pyproject.toml" not in files["exhibits-manifest.json"]
