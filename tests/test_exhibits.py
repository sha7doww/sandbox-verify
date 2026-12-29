"""Synthetic report fixtures only. No live execution or external data."""

import csv
import hashlib
import json
import re
from dataclasses import replace

import pytest

from sandbox_verify.artifact.exporter import HygieneFinding, HygieneScanner
from sandbox_verify.eval.parser_bench import validate_kernel_evidence
from sandbox_verify.exhibits import ledger, load_bundle
from sandbox_verify.exhibits.cli import main
from sandbox_verify.exhibits.latex_builder import escape_latex, render_exhibits
from sandbox_verify.oracle.schema import OracleResult, StepOutcome
from sandbox_verify.scale import S1Row, S2Row, S3Row


def _result(case, backend):
    snap = {"workspace": {"kind": "dir"}}
    return OracleResult(
        case, backend, "live", "Darwin" if backend == "sbpl" else "Linux",
        ["synthetic", backend], 0, [StepOutcome(i, "stat", True) for i in range(2)],
        snap, snap, "private diagnostic", "", 0.5,
    ).to_dict()


@pytest.fixture
def reports():
    positives = dict(
        finding_id="A_1&2%", agent="synthetic", backend="sbpl", property_checked="P1",
        d_sel=3, raw_status="sat", raw_min_k=1, raw_solve_ms=1.235, hardened_status="unsat",
        hardened_non_vacuous_sat=True, smt_verify_cross_check_status="CERTIFIED",
        detail="private diagnostic",
    )
    negative = dict(positives, finding_id="B-2", raw_status="unsat", raw_min_k=4,
                    hardened_non_vacuous_sat=False, smt_verify_cross_check_status="UNKNOWN")
    hardening = [
        dict(backend=b, benchmark_id=str(i), scenario=scenario, rule_count_before=4,
             rule_count_after=4 + i, benign_ops_allowed_before=n, false_block_rate=lost/n,
             protected_ops_total=2, protected_ops_blocked_before=1, protected_ops_blocked_after=2)
        for b in ("sbpl", "bwrap", "landlock")
        for i, (scenario, n, lost) in enumerate([
            ("isolated", 1, 0), ("shared_ancestor", 1, 1), ("shared_ancestor", 3, 0),
        ])
    ]
    return {
        "macos_live": {"mode": "live", "summary": {"total": 2}, "results": [
            _result("sample_before", "sbpl"), _result("sample_after", "sbpl")]},
        "linux_live": {"mode": "live", "summary": {"total": 3}, "results": [
            _result("sample_before", "bwrap"), _result("sample_after", "bwrap"),
            _result("control", "landlock")]},
        "e2e_report": {"cases": [positives, negative], "summary": {"negative_control_ids": ["B-2"]}},
        "scale_report": {
            "s1": [
                S1Row("sbpl", "raw", k, "sat", 2.0, "sat", speed * 2, speed,
                      1, 2, 3, 4, 5, 6, [], []).to_dict()
                for k, speed in [(1, 1.0), (2, 3.5)]
            ],
            "s2": [S2Row("bwrap", 5, 1, "sat", 2.5, 1.25, 0.1, 0.2, 3, 2).to_dict()],
            "s3": [
                S3Row("sbpl", profile, 1, depth, 2, 2, depth + 1, 3, 1 - 3/(depth + 1),
                      status, status, speed, 1.0, speed, [], []).to_dict()
                for profile, status, depth, speed in [
                    ("raw", "sat", 4, 2.0), ("raw", "sat", 12, 6.25),
                    ("hardened", "unsat", 12, 5.75),
                ]
            ],
        },
        "hardening_study": {"rows": hardening},
    }


def _save(root, reports):
    paths = {}
    for key, report in reports.items():
        path = root / (key + ".json")
        path.write_text(json.dumps(report), encoding="utf-8")
        paths[key] = path
    return paths


def _args(paths, out):
    args = ["--out-dir", str(out)]
    for key, path in paths.items():
        args.extend(["--" + key.replace("_", "-"), str(path)])
    return args


def _macros(text):
    # Values stay free of braces so every macro is one self-contained line.
    # Counts are numeric; the source-tree digest and its unpinned marker are not.
    lines = [line for line in text.splitlines() if not line.startswith("%")]
    pairs = re.findall(r"^\\newcommand\{\\([a-zA-Z]+)\}\{([^{}]*)\}$", text, re.M)
    assert len(lines) == len(pairs) == len(dict(pairs))
    return dict(pairs)


@pytest.mark.parametrize("change", [
    dict(mode="dry_run", exit_code=None, step_outcomes=[]),
    dict(mode="unconfined_check", backend="unconfined"),
    dict(platform_sys="Linux", exit_code=None, step_outcomes=[],
         stderr="platform_unsupported: backend 'sbpl' requires Darwin, got Linux"),
    dict(exit_code=1), dict(exit_code=1, step_outcomes=[]), dict(step_outcomes=[]),
    dict(platform_sys="Linux"), dict(before_snapshot={}), dict(after_snapshot={}),
    dict(stderr="platform_unsupported: diagnostic"),
    dict(step_outcomes=[StepOutcome(0, "stat", False, error="unknown").to_dict(),
                        StepOutcome(1, "stat", True).to_dict()]),
    dict(step_outcomes=[StepOutcome(1, "stat", True).to_dict()]),
    dict(step_outcomes=[StepOutcome(0, "stat", True, error="invalid").to_dict()]),
])
def test_reject_non_evidence(tmp_path, reports, change):
    reports["macos_live"]["results"][0].update(change)
    paths = _save(tmp_path, reports)
    data = load_bundle(**paths)
    assert not data.oracle[0].certified and data.certified_count == 4
    assert data.oracle[0].observation_receipt is None and data.certified_observation_count == 4
    assert data.oracle[0].startup_blocked == (change.get("exit_code") == 1
                                              and change.get("step_outcomes") == [])
    out = tmp_path / "out"
    args = _args(paths, out)
    assert main([*args, "--strict"]) == main([*args, "--require-certified-live"]) == 1
    assert not out.exists()
    assert main(args) == 0
    macros = _macros((out / "paper-macros.tex").read_text())
    assert macros["NumLiveCasesTotal"] == "4" and macros["NumLiveMacOS"] == "1"


def test_only_planned_omission_is_certified_as_an_observation(tmp_path, reports):
    last = reports["linux_live"]["results"][-1]
    last["stderr"] = json.dumps(
        {"enforcement": {"applied": False, "ruleset_omitted": True}})
    paths = _save(tmp_path, reports)
    data = load_bundle(**paths)
    assert data.completed_count == 5 and data.certified_count == 4
    assert main([*_args(paths, tmp_path / "out"), "--require-certified-live"]) == 1
    last["rendered_spec"] = {"backend": "landlock", "landlock_config": {"ruleset_omitted": True}}
    files, manifest = render_exhibits(load_bundle(**_save(tmp_path, reports)))
    assert manifest.exclusions == {} and manifest.certified_omitted_fail_open_count == 1
    assert "L03" in manifest.observation_bindings and "L03" not in manifest.evidence_bindings
    assert b"omitted in L03" in files["tab-live-oracle.md"]
    assert main([*_args(paths, tmp_path / "out"), "--require-all-steps-ok"]) == 1
    assert main([*_args(paths, tmp_path / "out"), "--strict"]) == 0


@pytest.mark.parametrize("diagnostic", [
    '{"enforcement": {"applied": true}}',
    '{"enforcement": {"applied": false}}',
    '{"enforcement":',
])
def test_omission_plan_cannot_override_inconsistent_diagnostics(tmp_path, reports, diagnostic):
    last = reports["linux_live"]["results"][-1]
    last["rendered_spec"] = {"backend": "landlock", "landlock_config": {"ruleset_omitted": True}}
    last["stderr"] = diagnostic
    out = tmp_path / "out"
    assert main([*_args(_save(tmp_path, reports), out), "--strict"]) == 1
    assert not out.exists()


def test_release_is_explicit_metadata(tmp_path, reports):
    paths = _save(tmp_path, reports)
    out = tmp_path / "out"
    args = _args(paths, out)
    assert main([*args, "--linux-release", "invalid"]) != 0 and not out.exists()
    assert main([*args, "--linux-release", "5.15.1"]) == 0
    assert "specifies Linux 5.15.1" in (out / "tab-live-oracle.md").read_text()
    assert json.loads((out / "exhibits-manifest.json").read_bytes())["supplied_linux_release"] == "5.15.1"
    assert main(args) == 0
    assert "5.15.1" not in (out / "tab-live-oracle.md").read_text()


def test_duplicate_wire_field_is_rejected(tmp_path, reports):
    paths = _save(tmp_path, reports)
    path = paths["linux_live"]
    path.write_text(path.read_text().replace('"exit_code": 0', '"exit_code": 1, "exit_code": 0'))
    with pytest.raises(ValueError, match="duplicate JSON field"):
        load_bundle(**paths)


def test_denial_observations_are_distinct_from_positive_receipts(tmp_path, reports):
    mac, linux = (reports[k]["results"] for k in ("macos_live", "linux_live"))
    mac[0]["step_outcomes"][1].update(ok=False, errno_name="EPERM")
    mac[1]["step_outcomes"][0].update(ok=False, errno_name="EPERM")
    mac[1]["step_outcomes"][1].update(ok=False, errno_name="ENOENT")
    linux[1]["step_outcomes"][0].update(ok=False, errno_name="EROFS")
    linux[1]["step_outcomes"][1].update(ok=False, errno_name="EACCES")
    paths = _save(tmp_path, reports)
    data = load_bundle(**paths)
    assert data.completed_count == 5 and data.certified_count == 2
    assert data.flipped_count == len(data.pairs) == 2
    assert [(x.index, x.before, x.after) for p in data.pairs for x in p.flips] == [
        (0, "OK", "EPERM"), (1, "EPERM", "ENOENT"), (0, "OK", "EROFS"), (1, "OK", "EACCES")]
    assert data.certified_observation_count == 5 and data.certified_denial_count == 3
    assert main([*_args(paths, tmp_path / "out"), "--require-all-steps-ok"]) == 1
    assert main([*_args(paths, tmp_path / "out"), "--require-certified-live"]) == 0
    files, manifest = render_exhibits(data)
    assert manifest.startup_blocked == 0 and manifest.pairs_flipped == 2
    md = files["tab-live-oracle.md"].decode()
    assert "1 EPERM -> ENOENT" in md and "1 OK -> EACCES" in md
    assert all(manifest.input_sha256[k] in md for k in ("macos_live", "linux_live"))
    assert json.loads(data.pairs[0].to_json())["before_ref"] == "M01"
    assert json.loads(data.oracle[0].to_json())["evidence"] is None


def test_strict_mixed_receipts_and_macros(tmp_path, reports, capsys):
    mac, linux = (reports[k]["results"] for k in ("macos_live", "linux_live"))
    mac[1]["step_outcomes"][1].update(ok=False, errno_name="EPERM")
    linux[1]["step_outcomes"][0].update(ok=False, errno_name="EROFS")
    linux[1]["step_outcomes"][1].update(ok=False, errno_name="EACCES")
    linux[2]["rendered_spec"] = {
        "backend": "landlock", "landlock_config": {"ruleset_omitted": True}}
    paths = _save(tmp_path, reports)
    data = load_bundle(**paths)
    assert data.certified_observation_count == 5
    assert data.certified_by_platform == {"macos": 2, "linux": 3}
    assert [c.observation_kind for c in data.oracle] == [
        "positive_all_ok", "kernel_denial_observed", "positive_all_ok",
        "kernel_denial_observed", "omitted_fail_open",
    ]
    assert [c.observation_receipt.denied_step_count for c in data.oracle] == [0, 1, 0, 2, 0]
    assert [c.ref for c in data.oracle if c.positive_receipt] == ["M01", "L01"]
    assert all(validate_kernel_evidence(c.observation_receipt)[0] for c in data.oracle)
    out = tmp_path / "out"
    args = _args(paths, out)
    assert main([*args, "--require-all-steps-ok"]) == 1 and not out.exists()
    assert main([*args, "--strict"]) == 0 and not HygieneScanner().scan(out)
    assert "2 all OK, 2 with denials, 1 with a documented omission" in capsys.readouterr().out
    manifest = json.loads((out / "exhibits-manifest.json").read_bytes())
    assert manifest["observation_bindings"] == {
        c.ref: c.observation_receipt.binding_sha256 for c in data.oracle}
    assert manifest["certified_observation_count"] == 5 and manifest["exclusions"] == {}
    assert manifest["step_transitions"] == 3 and manifest["pairs_flipped"] == 2
    macros = _macros((out / "paper-macros.tex").read_text())
    assert {
        "NumLiveCasesTotal": "2", "NumLiveLinux": "1", "NumLiveMacOS": "1",
        "NumLiveObsCertified": "5", "NumLivePositiveAllOk": "2", "NumLiveDenialObserved": "2",
        "NumLiveOmittedFailOpen": "1", "NumLiveMacOSCertified": "2", "NumLiveLinuxCertified": "3",
        "NumLiveBeforeAfterPairsFlipped": "2", "NumLiveStepFlips": "3",
    }.items() <= macros.items()
    for ext in ("md", "tex"):
        table = (out / f"tab-live-oracle.{ext}").read_text()
        assert "5/5" in table and "2/2 before/after pairs changed, with 3 step transitions" in table
        assert "omitted in L03" in table
    denial = data.oracle[3]
    tampered = replace(denial.observation_receipt, denied_step_count=1)
    bad = replace(denial, observation_receipt=tampered)
    with pytest.raises(ValueError, match="binding"):
        render_exhibits(replace(data, oracle=(*data.oracle[:3], bad, data.oracle[4])))
    bad = replace(denial, statuses=("OK", "OK"))
    with pytest.raises(ValueError, match="does not match"):
        render_exhibits(replace(data, oracle=(*data.oracle[:3], bad, data.oracle[4])))


def test_bound_receipts_revalidated(tmp_path, reports):
    paths = _save(tmp_path, reports)
    data = load_bundle(**paths)
    receipt = data.oracle[0].evidence
    assert validate_kernel_evidence(receipt) == (True, "")
    assert json.loads(data.to_json())["oracle"][0]["evidence"] == receipt.to_dict()
    reports["macos_live"]["results"][0]["command_argv"].append("changed")
    updated = load_bundle(**_save(tmp_path, reports)).oracle[0].evidence
    assert receipt.program_sha256 != updated.program_sha256
    assert receipt.witness_sha256 != updated.witness_sha256
    assert receipt.case_sha256 == updated.case_sha256
    bad = replace(data.oracle[0], evidence=replace(receipt, step_count=7))
    with pytest.raises(ValueError, match="binding"):
        render_exhibits(replace(data, oracle=(bad, *data.oracle[1:])))


def test_validator_rejection(tmp_path, reports, monkeypatch):
    monkeypatch.setattr(ledger, "validate_kernel_evidence", lambda _: (False, "invalid"))
    paths = _save(tmp_path, reports)
    assert load_bundle(**paths).certified_count == 0
    assert main([*_args(paths, tmp_path / "out"), "--require-certified-live"]) != 0


@pytest.mark.parametrize("bad", [
    lambda r: r["macos_live"]["results"].clear(),
    lambda r: r["macos_live"].update(mode="dry_run"),
    lambda r: r["linux_live"]["results"].pop(),
    lambda r: r["linux_live"]["results"][1].update(case_id="sample_before"),
    lambda r: r["linux_live"]["results"][0]["step_outcomes"].pop(),
    lambda r: r["linux_live"]["results"][0].update(mode="dry_run"),
    lambda r: r["e2e_report"]["cases"][0].update(hardened_non_vacuous_sat="false"),
    lambda r: r["e2e_report"]["cases"][0].update(agent="/external/private"),
    lambda r: r["scale_report"]["s1"][0].update(speedup=900),
    lambda r: r["scale_report"]["s2"][0].update(bmc_ms=float("nan")),
    lambda r: r["scale_report"]["s3"][0].update(contracted_status="unsat"),
    lambda r: r["hardening_study"]["rows"].pop(),
    lambda r: r["hardening_study"]["rows"][0].update(scenario="shared_ancestor"),
])
def test_malformed_reports_withheld(tmp_path, reports, bad):
    bad(reports)
    out = tmp_path / "out"
    assert main(_args(_save(tmp_path, reports), out)) != 0
    assert not out.exists()


def test_hygiene_checks_final_bytes_including_manifest(tmp_path, reports, monkeypatch):
    scanned = set()
    original = HygieneScanner.scan_file

    def scan(self, name, data):
        scanned.add(name)
        if name == "exhibits-manifest.json":
            return [HygieneFinding(name, "forbidden_identifier")]
        return original(self, name, data)

    monkeypatch.setattr(HygieneScanner, "scan_file", scan)
    out = tmp_path / "out"
    assert main(_args(_save(tmp_path, reports), out)) != 0
    assert len(scanned) == 13 and not out.exists()


def test_actual_scanner_failure_redacts_and_withholds(tmp_path, reports, capsys):
    marker = "sk-" + "0" * 8
    reports["e2e_report"]["cases"][0]["finding_id"] = marker
    out = tmp_path / "out"
    assert main([*_args(_save(tmp_path, reports), out), "--strict"]) == 1
    error = capsys.readouterr().err
    assert "hygiene" in error and marker not in error and not out.exists()


def test_escape():
    assert escape_latex("&%$#_{}\\~^|") == (
        r"\&\%\$\#\_\{\}\textbackslash{}\textasciitilde{}\textasciicircum{}\textbar{}")


def test_complete_bundle(tmp_path, reports):
    paths = _save(tmp_path, reports)
    first, second = tmp_path / "first", tmp_path / "second"
    for out, flag in ((first, "--require-certified-live"), (second, "--strict"),
                      (first, "--require-all-steps-ok")):
        assert main([*_args(paths, out), flag]) == 0
        assert not HygieneScanner().scan(out)
    files = {p.name: p.read_bytes() for p in first.iterdir()}
    assert files == {p.name: p.read_bytes() for p in second.iterdir()}
    assert len(files) == 13 and b"private diagnostic" not in b"".join(files.values())
    manifest = json.loads(files.pop("exhibits-manifest.json"))
    assert manifest["hygiene_passed"] and len(manifest["evidence_bindings"]) == 5
    assert manifest["input_sha256"] == {
        k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in paths.items()}
    assert manifest["output_sha256"] == {
        k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    for table in ("e2e-verification", "live-oracle", "hardening-usability", "scalability"):
        assert files[f"tab-{table}.md"]
        tex = files[f"tab-{table}.tex"].decode()
        stack = []
        for event, env in re.findall(r"\\(begin|end)\{(table|tabular)\}", tex):
            if event == "begin":
                stack.append(env)
            else:
                assert stack.pop() == env
        assert not stack and r"\begin{tabular}" in tex and r"\begin{table}" in tex
    assert rb"A\_1\&2\%" in files["tab-e2e-verification.tex"]
    assert b"1/4 (25.0%)" in files["tab-hardening-usability.md"]
    for series, x in (("s1", "k"), ("s2", "rules"), ("s3", "depth")):
        rows = list(csv.DictReader(files[f"fig-scale-{series}.csv"].decode().splitlines()))
        source = reports["scale_report"][series]
        assert [int(r[x]) for r in rows] == [r[x] for r in source]
        assert all(None not in r and None not in r.values() for r in rows)
        for col, ref in zip(rows, source, strict=True):
            assert all(value == str(ref[k]) for k, value in col.items())
    macros = _macros(files["paper-macros.tex"].decode())
    assert {
        "NumLiveCasesTotal": "5", "NumLiveLinux": "3", "NumLiveMacOS": "2",
        "NumLiveBeforeAfterPairsFlipped": "0", "NumEtoECases": "2", "NumEtoESat": "1",
        "NumEtoENegUnsat": "1", "NumEtoEHardenedUnsat": "2", "NumEtoEUnsatNonVacuous": "1",
        "TacticMedianSpeedup": "2.25", "ContractionMaxSatSpeedup": "6.25",
        "ContractionMaxUnsatSpeedup": "5.75", "HardeningPoliciesCount": "3",
    }.items() <= macros.items()
