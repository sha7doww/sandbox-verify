"""Offline regressions for oracle evidence and anonymous export.

All confined observations here are synthetic records. No backend is invoked.
"""

import hashlib
import json
import runpy
import sys
from dataclasses import replace

import pytest

from sandbox_verify.artifact.exporter import export_anonymous_artifact
from sandbox_verify.eval.parser_bench import (
    KernelEvidenceRecord, OracleMetricRow, evidence_from_oracle_result,
    observation_evidence_from_oracle_result, validate_kernel_evidence,
)
from sandbox_verify.eval.tables import EvaluationReport, render_json, render_latex, render_markdown
from sandbox_verify.oracle import (
    BackendExecSpec, OracleCase, OracleResult, StepOutcome, TraceStep, report_json, run_oracle_case,
)
from sandbox_verify.oracle.live_executor import execute_oracle_case


CASE = OracleCase("sample", "Synthetic trace", steps=(TraceStep("stat", "ws"),),
                  backend_spec=BackendExecSpec("sbpl", sbpl_profile="(version 1)"))
STEP = StepOutcome(0, "stat", True)
SNAPSHOT = {"ws": {"kind": "dir", "size": 1, "ino": 1, "dev": 1,
                   "sha256": None, "symlink_target": None}}


def _digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def _result(**changes):
    fields = dict(
        case_id=CASE.case_id, backend="sbpl", mode="live", platform_sys="Darwin",
        command_argv=["synthetic"], exit_code=0, step_outcomes=[STEP],
        before_snapshot=SNAPSHOT, after_snapshot=SNAPSHOT, duration_ms=1.0,
        stdout=json.dumps([STEP.to_dict()]), stderr="",
    )
    return OracleResult(**(fields | changes))


def _evidence(result, **changes):
    program = {
        "sbpl": CASE.backend_spec,
        "bwrap": BackendExecSpec("bwrap", bwrap_argv=["--unshare-all"]),
        "landlock": BackendExecSpec("landlock", landlock_config={"abi": 3, "rules": []}),
        "unconfined": BackendExecSpec("unconfined"),
    }[result.backend]
    case = replace(CASE, backend_spec=program)
    fields = dict(
        case_sha256=_digest(case.to_dict()), program_sha256=_digest(program.to_dict()),
        expected_property=case.expected_property,
    )
    return evidence_from_oracle_result(result, **(fields | changes))


def _observation(result, **changes):
    return observation_evidence_from_oracle_result(
        result, case_sha256=_digest(CASE.to_dict()),
        program_sha256=_digest((result.rendered_spec or CASE.backend_spec).to_dict()),
        expected_property=CASE.expected_property, **changes,
    )


def test_legacy_positive_receipt_has_the_same_binding():
    result = _result()
    assert result.enforcement_state() == "enforced"
    assert result.is_certified_live_observation()
    receipt = _observation(result)
    assert receipt == _evidence(result)
    legacy = receipt.to_dict()
    assert legacy.pop("observation_kind") == "positive_all_ok"
    assert legacy.pop("denied_step_count") == 0
    binding = legacy.pop("binding_sha256")
    encoded = json.dumps(legacy, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(encoded).hexdigest() == binding
    assert validate_kernel_evidence(KernelEvidenceRecord(**legacy, binding_sha256=binding))[0]


@pytest.mark.parametrize("errno", ["EPERM", "EROFS", "EACCES", "ENOENT"])
def test_observation_accepts_labelled_denials_without_positive_confirmation(errno):
    result = _result(step_outcomes=[STEP, StepOutcome(1, "stat", False, errno, "denied")])
    assert result.is_certified_live_observation()
    assert not result.is_certified_live_kernel()
    with pytest.raises(ValueError, match="successful"):
        _evidence(result)
    receipt = _observation(result)
    assert receipt.observation_kind == "kernel_denial_observed"
    assert receipt.denied_step_count == 1 and receipt.step_count == 2
    restored = KernelEvidenceRecord(**json.loads(json.dumps(receipt.to_dict())))
    assert validate_kernel_evidence(restored)[0]
    with pytest.raises(ValueError, match="positive"):
        OracleMetricRow(result.case_id, result.backend, "CONFIRMED", 1, receipt)
    changed = _observation(replace(result, step_outcomes=[STEP, replace(STEP, index=1)]))
    assert changed.witness_sha256 != receipt.witness_sha256
    assert changed.binding_sha256 != receipt.binding_sha256


@pytest.mark.parametrize("denied", [False, True])
def test_omitted_observation_requires_explicit_opt_in(denied):
    result = _result(
        backend="landlock", platform_sys="Linux",
        rendered_spec=BackendExecSpec("landlock", landlock_config={"ruleset_omitted": True}),
        step_outcomes=[StepOutcome(0, "stat", False, "EACCES") if denied else STEP],
    )
    assert result.enforcement_state() == "omitted_fail_open"
    assert not result.is_certified_live_kernel()
    assert not result.is_certified_live_observation()
    with pytest.raises(ValueError):
        _observation(result)
    assert result.is_certified_live_observation(allow_omitted_ruleset=True)
    record = _observation(result, allow_omitted_ruleset=True)
    assert record.observation_kind == "omitted_fail_open"
    assert record.denied_step_count == int(denied)
    assert validate_kernel_evidence(record)[0]
    with pytest.raises(ValueError):
        _evidence(result)


@pytest.mark.parametrize("changes", [
    dict(mode="dry_run", exit_code=None, step_outcomes=[]),
    dict(mode="unconfined_check", backend="unconfined"),
    dict(backend="unconfined", command_argv=["python", "-I", "-S", "/fixture/replay.py"]),
    dict(exit_code=1), dict(exit_code=124), dict(exit_code=-9),
    dict(platform_sys="Linux"), dict(stderr="platform_unsupported: diagnostic"),
    dict(step_outcomes=[]), dict(step_outcomes=[replace(STEP, index=False)]),
    dict(step_outcomes=[STEP, STEP]), dict(step_outcomes=[replace(STEP, op="unknown")]),
    dict(step_outcomes=[replace(STEP, error="unexpected")]),
    dict(step_outcomes=[replace(STEP, errno_name="EPERM")]),
    dict(step_outcomes=[replace(STEP, ok=0, errno_name="EPERM")]),
    *(dict(step_outcomes=[replace(STEP, ok=False, errno_name=e, error="unlabelled")])
      for e in (None, "", "  ", 1)),
])
def test_ineligible_observations_rejected_even_with_omission_opt_in(changes):
    result = _result(**changes)
    if result.backend == "unconfined":
        assert result.enforcement_state() == "unconfined"
    assert not result.is_certified_live_observation(allow_omitted_ruleset=True)
    with pytest.raises(ValueError):
        _observation(result, allow_omitted_ruleset=True)


@pytest.mark.parametrize("field", ["before_snapshot", "after_snapshot"])
def test_denial_receipt_requires_both_snapshots(field):
    result = _result(step_outcomes=[replace(STEP, ok=False, errno_name="EPERM")], **{field: {}})
    with pytest.raises(ValueError, match="snapshot"):
        _observation(result)


def test_observation_binding_detects_otherwise_valid_kind_and_count_changes():
    result = _result(backend="landlock", platform_sys="Linux",
                     rendered_spec=BackendExecSpec("landlock", landlock_config={"abi": 3}),
                     step_outcomes=[STEP, StepOutcome(1, "stat", False, "EACCES")])
    receipt = _observation(result)
    for changes in (dict(observation_kind="omitted_fail_open"), dict(denied_step_count=2),
                    dict(observation_kind="positive_all_ok", denied_step_count=0)):
        tampered = replace(receipt, **changes)
        assert tampered.binding_digest() != receipt.binding_sha256
        valid, reason = validate_kernel_evidence(tampered)
        assert not valid and "binding" in reason


@pytest.mark.parametrize("kind,denied", [
    ("positive_all_ok", 1), ("positive_all_ok", False), ("kernel_denial_observed", 0),
    ("kernel_denial_observed", -1), ("kernel_denial_observed", 2),
    ("kernel_denial_observed", True), ("omitted_fail_open", 0), ("unknown", 0),
])
def test_inconsistent_receipt_rejected_even_with_updated_digest(kind, denied):
    bad = replace(_evidence(_result()), observation_kind=kind, denied_step_count=denied)
    assert not validate_kernel_evidence(replace(bad, binding_sha256=bad.binding_digest()))[0]


def test_preview_local_and_live_wire_modes_are_distinct():
    dry = run_oracle_case(CASE)
    local = run_oracle_case(CASE, mode="unconfined_check")
    live = _result()
    rows = json.loads(report_json([dry, local, live]))
    assert [(r["mode"], r["backend"]) for r in rows] == [
        ("dry_run", "sbpl"), ("unconfined_check", "unconfined"), ("live", "sbpl"),
    ]
    assert [OracleResult.from_dict(r) for r in rows] == [dry, local, live]
    for result in (dry, local):
        assert not result.is_certified_live_kernel()
        with pytest.raises(ValueError):
            _evidence(result)
    for mode in ("live", "unrecognized"):
        with pytest.raises(ValueError):
            run_oracle_case(CASE, mode=mode)


def test_legacy_direct_replay_cannot_be_exported_or_imported_as_live():
    local = execute_oracle_case(CASE, mode="unconfined_check")
    assert not local.is_certified_live_kernel()
    data = local.to_dict()
    assert data["mode"] == "unconfined_check"
    assert OracleResult.from_dict(data).mode == "unconfined_check"
    for backend in ("unconfined", "sbpl"):
        with pytest.raises(ValueError):
            OracleResult.from_dict(dict(data, mode="live", backend=backend))


@pytest.mark.parametrize("changes", [
    {"mode": "unrecognized"}, {"backend": "unknown"}, {"backend": "unconfined"},
    {"mode": "dry_run", "step_outcomes": []}, {"mode": "dry_run", "exit_code": None},
    {"mode": "unconfined_check"}, {"exit_code": False}, {"exit_code": "0"},
    {"exit_code": None, "step_outcomes": [], "stderr": ""},
    {"exit_code": None, "step_outcomes": [], "stderr": "platform_unsupported: fabricated"},
    {"rendered_spec": BackendExecSpec("bwrap")},
])
def test_invalid_result_rejected_at_construction_and_import(changes):
    with pytest.raises(ValueError):
        _result(**changes)
    with pytest.raises(ValueError):
        OracleResult.from_dict(_result().to_dict() | changes)


def test_wrong_platform_diagnostic_round_trips_without_certification():
    def never_spawn(*args, **kwargs):
        pytest.fail("unsupported platform must not spawn a process")

    result = execute_oracle_case(CASE, mode="live", platform_name="Linux",
                                 subprocess_runner=never_spawn)
    assert result.exit_code is None and result.stderr.startswith("platform_unsupported:")
    assert OracleResult.from_dict(result.to_dict()) == result
    assert not result.is_certified_live_kernel()
    with pytest.raises(ValueError):
        replace(result, step_outcomes=[STEP])


@pytest.mark.parametrize("changes", [
    {"step_outcomes": []}, {"platform_sys": "Linux"},
    {"step_outcomes": [StepOutcome(0, "stat", False, "ENOENT", "missing")]},
    {"step_outcomes": [replace(STEP, error="observation error")]},
    {"step_outcomes": [replace(STEP, errno_name="EACCES")]},
    {"step_outcomes": [replace(STEP, ok="true")]},
    {"step_outcomes": [replace(STEP, index=1)]},
    {"step_outcomes": [replace(STEP, op="unknown")]},
    {"exit_code": 126, "step_outcomes": []},
    {"exit_code": 124, "stderr": "timed out"},
    {"backend": "landlock", "platform_sys": "Linux",
     "rendered_spec": BackendExecSpec("landlock", landlock_config={"ruleset_omitted": True})},
    {"backend": "landlock", "platform_sys": "Linux",
     "stderr": '{"enforcement": {"applied": false, "ruleset_omitted": true}}'},
])
def test_inconclusive_or_failed_traces_cannot_support_confirmation(changes):
    result = _result(**changes)
    assert not result.is_certified_live_kernel()
    with pytest.raises(ValueError):
        _evidence(result)


@pytest.mark.parametrize("snapshot", [{}, {"file": {"kind": "file", "sha256": None}}])
def test_incomplete_snapshots_do_not_become_evidence(snapshot):
    for name in ("before_snapshot", "after_snapshot"):
        with pytest.raises(ValueError, match="snapshot"):
            _evidence(_result(**{name: snapshot}))


@pytest.mark.parametrize("backend,system", [("sbpl", "Darwin"), ("bwrap", "Linux"),
                                            ("landlock", "Linux")])
def test_bound_evidence_survives_json_and_both_tables(backend, system):
    metadata = '{"enforcement": {"applied": true}}' if backend == "landlock" else ""
    result = _result(backend=backend, platform_sys=system, stderr=metadata)
    assert result.is_certified_live_kernel()
    evidence = _evidence(result)
    assert isinstance(evidence, KernelEvidenceRecord)
    assert validate_kernel_evidence(evidence)[0]
    assert evidence.step_count == 1 and evidence.snapshot_verified
    row = OracleMetricRow("sample", backend, status="LIVE-CONFIRMED",
                          latency_ms=result.duration_ms, evidence=evidence)
    report = EvaluationReport(oracle=(row,))
    recovered = EvaluationReport.from_json(render_json(report))
    assert recovered == report
    for render in (render_markdown, render_latex):
        assert "Certified kernel (LIVE-CONFIRMED)" in render(recovered)


def test_witness_binds_steps_and_final_observations():
    original = _evidence(_result())
    for result in (
        _result(step_outcomes=[replace(STEP, detail={"size": 3})]),
        _result(after_snapshot={"ws": dict(SNAPSHOT["ws"], ino=2)}),
    ):
        changed = _evidence(result)
        assert changed.witness_sha256 != original.witness_sha256
        assert changed.binding_sha256 != original.binding_sha256


@pytest.mark.parametrize("field", ["case_sha256", "program_sha256", "expected_property"])
def test_factory_rejects_missing_bindings(field):
    with pytest.raises(ValueError, match=field):
        _evidence(_result(), **{field: ""})


@pytest.mark.parametrize("payload", [True, "confirmed", {}, {"unexpected": 1}])
def test_json_import_rejects_malformed_receipts(payload):
    data = json.loads(render_json(EvaluationReport()))
    data["oracle"] = [dict(benchmark_id="sample", backend="sbpl", status="CONFIRMED",
                           latency_ms=1, evidence=payload)]
    with pytest.raises(ValueError, match="evidence"):
        EvaluationReport.from_json(json.dumps(data))


@pytest.mark.parametrize("changes", [
    {"case_id": ""}, {"backend": "unconfined"}, {"mode": "dry_run"}, {"platform_sys": "Linux"},
    {"exit_code": False}, {"exit_code": 124}, {"step_count": 0}, {"step_count": True},
    {"expected_property": " "}, {"snapshot_verified": False}, {"snapshot_verified": 1},
    {"case_sha256": "g" * 64}, {"program_sha256": "0" * 63}, {"witness_sha256": ""},
    {"case_sha256": "0" * 64}, {"program_sha256": "a" * 64}, {"expected_property": "P2"},
])
def test_invalid_or_changed_evidence_rejected_on_import(changes):
    bad = replace(_evidence(_result()), **changes)
    valid, reason = validate_kernel_evidence(bad)
    assert not valid and reason
    data = json.loads(render_json(EvaluationReport()))
    data["oracle"] = [dict(benchmark_id="sample", backend="sbpl", outcome="CONFIRMED",
                           latency_ms=1, evidence=bad.to_dict())]
    with pytest.raises(ValueError):
        EvaluationReport.from_json(json.dumps(data))


@pytest.mark.parametrize("status", [
    "CONFIRMED", "LIVE-CONFIRMED", "LIVE_CONFIRMED", "KERNEL-CONFIRMED", " Kernel Confirmed ",
    "ＣＯＮＦＩＲＭＥＤ", "KERNEL_CONFIRMATION",
])
def test_bare_claim_rejected_at_construction_import_and_rendering(status):
    with pytest.raises(ValueError, match="evidence"):
        OracleMetricRow("sample", "sbpl", status=status, latency_ms=1)
    row = OracleMetricRow("sample", "sbpl", "UNVERIFIED", 1)
    report = EvaluationReport(oracle=(row,))
    data = json.loads(render_json(report))
    data["oracle"][0]["outcome"] = status
    with pytest.raises(ValueError, match="evidence"):
        EvaluationReport.from_json(json.dumps(data))
    # Simulate a row altered after construction, bypassing the frozen dataclass.
    object.__setattr__(row, "outcome", status)
    for render in (render_json, render_markdown, render_latex):
        with pytest.raises(ValueError, match="evidence"):
            render(report)


def test_bindings_must_match_row_and_be_rechecked_before_rendering():
    evidence = _evidence(_result())
    for case, backend in (("other", "sbpl"), ("sample", "bwrap")):
        with pytest.raises(ValueError, match="match"):
            OracleMetricRow(case, backend, "CONFIRMED", 1, evidence)
    with pytest.raises(ValueError):
        OracleMetricRow("sample", "sbpl", "CONFIRMED", 1, evidence.to_dict())
    row = OracleMetricRow("sample", "sbpl", "CONFIRMED", 1, evidence)
    object.__setattr__(evidence, "step_count", 2)
    for render in (render_json, render_markdown, render_latex):
        with pytest.raises(ValueError, match="binding"):
            render(EvaluationReport(oracle=(row,)))


@pytest.mark.parametrize("status", [
    "DRY_RUN", "UNCONFINED_CHECK", "STARTUP_FAILED", "PLATFORM_UNSUPPORTED",
    "UNVERIFIED", "UNCONFIRMED", "LIVE_UNCONFIRMED",
])
def test_no_automatic_promotion(status):
    report = EvaluationReport(oracle=(OracleMetricRow("sample", "sbpl", status, 1),))
    assert EvaluationReport.from_json(render_json(report)) == report
    for render in (render_markdown, render_latex):
        assert "Unconfirmed" in render(report) and "Certified kernel" not in render(report)


def test_member_names_and_final_bytes_are_scanned_and_redacted(tmp_path):
    root = tmp_path / "source"
    folder = root / "tests/unit"
    folder.mkdir(parents=True)
    (folder / "marker-12.py").write_bytes(b"\xff")
    (folder / "marker-34").mkdir()
    (folder / "marker-34/test.py").write_text("clean")
    (folder / "safe.py").write_text("clean\nmarker-56")
    output = tmp_path / "out"
    manifest = export_anonymous_artifact(
        root, output, deny_patterns=[r"^marker-\d+(\.py)?$", "marker-56"],
        required_files=["tests/unit/marker-12.py"],
    )
    issues = {(f.path, f.kind, f.line) for f in manifest.hygiene_findings}
    assert ("<redacted>", "forbidden_identifier", None) in issues
    assert ("<redacted>", "missing_required_file", None) in issues
    assert ("tests/unit/safe.py", "forbidden_identifier", 2) in issues
    assert not manifest.export_files and "marker-" not in manifest.to_json()


def test_required_inventory_checks_copied_members_without_expanding_scope(tmp_path):
    root = tmp_path / "source"
    (root / "tests").mkdir(parents=True)
    (root / "pyproject.toml").write_text("clean")
    (root / "tests/draft.py").write_text("clean")
    archive = tmp_path / "release.tar.gz"
    required = ("pyproject.toml", "missing", "tests/draft.py")
    manifest = export_anonymous_artifact(root, tmp_path / "out", required_files=iter(required),
                                         tarball=archive)
    assert [(f.path, f.kind) for f in manifest.hygiene_findings] == [
        ("missing", "missing_required_file"), ("tests/draft.py", "missing_required_file"),
    ]
    assert not manifest.passed and not archive.exists()
    assert [f.path for f in manifest.export_files] == ["pyproject.toml"]
    assert export_anonymous_artifact(root, tmp_path / "ok", required_files=required[:1]).passed


@pytest.mark.parametrize("flags,expected", [([], 1), (["--strict"], 1), (["--allow-findings"], 0)])
@pytest.mark.parametrize("kind", ["filename", "host", "missing"])
def test_cli_fails_closed_and_withholds_archives(tmp_path, monkeypatch, flags, expected, kind):
    root, out, archive = tmp_path / "source", tmp_path / "out", tmp_path / "release.tar.gz"
    folder = root / "tests/unit"
    folder.mkdir(parents=True)
    prefix = "/synthetic/install.with+chars/"
    if kind == "filename":
        (folder / "marker.py").write_text("clean")
        args = ["--deny-pattern", r"^marker\.py$"]
    elif kind == "host":
        (folder / "sample").write_text(prefix + "unit")
        args = ["--extra-host-prefix", prefix]
    else:
        args = ["--required-file", "absent.py"]
    monkeypatch.setattr(sys, "argv", ["artifact", "export", "--source", str(root),
                                      "--out-dir", str(out), "--tarball", str(archive),
                                      *args, *flags])
    with pytest.raises(SystemExit) as status:
        runpy.run_module("sandbox_verify.artifact.cli", run_name="__main__")
    assert status.value.code == expected
    payload = (out / "export-manifest.json").read_text()
    assert not json.loads(payload)["passed"] and not archive.exists()
    assert prefix not in payload and "marker.py" not in payload
