"""Local-only POSIX fixture, serialization, and offline layout tests."""

import ctypes
import hashlib
import json
import os
import stat
import struct
import subprocess
import sys
from dataclasses import replace
from pathlib import Path

import pytest

from sandbox_verify.oracle import (
    BackendExecSpec, InitialEntry, OracleCase, OracleResult, StepOutcome, TraceStep,
    materialize_case, report_json, run_batch, run_oracle_case, snapshot_tree,
)
from sandbox_verify.oracle import landlock_helper as ll


@pytest.fixture(autouse=True)
def local_processes_only(monkeypatch):
    """Limit process creation to the local driver and the two CLI test modes."""
    popen = subprocess.Popen

    def checked(argv, *args, **kwargs):
        assert not kwargs.get("shell") and not kwargs.get("executable")
        assert argv[0] == sys.executable
        if argv[1:3] == ["-m", "sandbox_verify.oracle.cli"]:
            assert argv[argv.index("--mode") + 1] in {"dry_run", "unconfined_check"}
        else:
            assert argv[1:3] == ["-I", "-S"] and len(argv) == 4
            assert Path(argv[-1]).name == "replay.py"
        return popen(argv, *args, **kwargs)

    monkeypatch.setattr(subprocess, "Popen", checked)


def example(**changes):
    return replace(OracleCase("case-a", "A small POSIX fixture"), **changes)


def roundtrip(record):
    data = record.to_dict()
    assert data == json.loads(json.dumps(data))
    assert type(record).from_dict(data) == record


def test_records_roundtrip():
    entry = InitialEntry("{WS}/file", "file", "résumé", mode=0o640)
    step = TraceStep("open_read", entry.path)
    spec = BackendExecSpec("bwrap", bwrap_argv=["{WS}"], extra_env={"NAME": "value"})
    case = example(initial_entries=[entry], steps=[step], backend_spec=spec,
                   check_paths=["{WS}/file"], aux_roots=["tmp", "data"])
    for record in (entry, step, spec, case, StepOutcome(0, "stat", False, "ENOENT", "missing")):
        roundtrip(record)
    assert OracleCase.from_dict({"case_id": "a", "description": ""}).aux_roots == ("tmp",)
    assert case.to_dict()["initial_entries"][0]["content"] == "résumé"
    roundtrip(run_oracle_case(case))


@pytest.mark.parametrize("data", [
    {"steps": [{"op": "copy", "path": "a"}]},
    {"steps": [{"op": "rename", "path": "a"}]},
    {"steps": [{"op": "symlink", "path": "a"}]},
    {"initial_entries": [{"path": "x", "kind": "device"}]},
    {"initial_entries": [{"path": "x", "kind": "file", "mode": -1}]},
    {"backend_spec": {"backend": "other"}},
    {"backend_spec": {"backend": "bwrap", "bwrap_argv": "invalid"}},
    {"aux_roots": "tmp"},
])
def test_invalid_case_data(data):
    with pytest.raises(ValueError):
        OracleCase.from_dict(dict(case_id="a", description="", **data))


def test_canonical_tree_and_substitution(tmp_path, monkeypatch):
    # Emulate a system temporary path reached through a directory alias.
    parent = tmp_path / "canonical folder"
    parent.mkdir()
    alias = tmp_path / "alias"
    alias.symlink_to(parent, target_is_directory=True)
    monkeypatch.setattr("tempfile.tempdir", str(alias))
    case = example(
        workspace_rel="project/ws", aux_roots=("tmp", "cache"),
        initial_entries=(
            InitialEntry("{WS}/via", "symlink", target="{AUX:cache}/f"),
            InitialEntry("{AUX:cache}/f", "file", "data", mode=0o640),
            InitialEntry("{ROOT}/project/ws/dir", "dir", mode=0o750),
            InitialEntry("tmp/dangling", "symlink", target="missing"),
        ),
        check_paths=("{WS}/via", "{TMP}/dangling"),
        backend_spec=BackendExecSpec(
            "sbpl", sbpl_profile="{WS} {TMP} {ROOT} {AUX:cache}",
            extra_env={"CACHE": "{AUX:cache}"},
        ),
    )
    with materialize_case(case) as fixture:
        root = fixture.root
        workspace = root / "project/ws"
        assert root.is_relative_to(parent.resolve())
        assert root == root.resolve()
        assert fixture.workspace == workspace
        assert fixture.check_paths == (workspace / "via", root / "tmp/dangling")
        assert fixture.backend_spec.sbpl_profile == f"{workspace} {root}/tmp {root} {root}/cache"
        assert fixture.backend_spec.extra_env == {"CACHE": str(root / "cache")}
        assert stat.S_IMODE((workspace / "dir").stat().st_mode) == 0o750
        assert stat.S_IMODE((root / "cache/f").stat().st_mode) == 0o640
        assert (workspace / "via").read_text() == "data"
        assert fixture.replay_script.is_file()
        assert not fixture.replay_script.is_relative_to(root)
        tree = snapshot_tree(root)
        assert tree == snapshot_tree(root)
        assert list(tree) == sorted(tree)
        assert tree["project/ws/via"]["symlink_target"] == str(root / "cache/f")
        assert tree["tmp/dangling"]["symlink_target"] == "missing"
        assert tree["tmp/dangling"]["sha256"] is None
        assert tree["cache/f"]["sha256"] == hashlib.sha256(b"data").hexdigest()
        assert tree["cache/f"].keys() == {"kind", "size", "ino", "dev", "sha256", "symlink_target"}
        assert tree["project/ws/dir"]["kind"] == "dir"
    assert not root.parent.exists()
    assert case.backend_spec.extra_env == {"CACHE": "{AUX:cache}"}


@pytest.mark.parametrize("changes", [
    {"workspace_rel": ".."},
    {"aux_roots": ("../aux",)},
    {"initial_entries": (InitialEntry("{ROOT}/../file", "file"),)},
    {"initial_entries": (InitialEntry("ws/link", "symlink", target="/outside"),)},
    {"steps": (TraceStep("open_read", "/outside"),)},
    {"steps": (TraceStep("symlink", "ws/alias", target="../outside"),)},
    {"steps": (TraceStep("rename", "ws/x", dest="{WS}/../../x"),)},
    {"steps": (TraceStep("rename", "{ROOT}", dest="tmp/name"),)},
    {"check_paths": ("{AUX:unknown}/x",)},
    {"steps": (TraceStep("stat", "ws/\x00"),)},
])
def test_reject_invalid_fixture_paths(changes):
    with pytest.raises(ValueError):
        run_oracle_case(example(**changes), mode="dry_run")


def test_all_operations_and_snapshot_diff():
    content = 'line one\n"quoted" \\ λ {WS}'
    case = example(
        initial_entries=[
            InitialEntry("ws/start", "file", "old"),
            InitialEntry("ws/remove", "file", "temporary"),
        ],
        steps=[
            TraceStep("open_read", "{WS}/start"),
            TraceStep("open_write", "{WS}/start", content="new"),
            TraceStep("mkdir", "{WS}/dir"),
            TraceStep("create_file", "{WS}/dir/n", content=content),
            TraceStep("symlink", "{WS}/dir/s", target="n"),
            TraceStep("link", "{WS}/dir/n", dest="{WS}/hard"),
            TraceStep("rename", "{WS}/dir", dest="{TMP}/moved"),
            TraceStep("stat", "{TMP}/moved/s"),
            TraceStep("open_read", "{TMP}/moved/s"),
            TraceStep("unlink", "{WS}/remove"),
        ],
    )
    result = run_oracle_case(case, mode="unconfined_check")
    assert (result.mode, result.backend) == ("unconfined_check", "unconfined")
    assert result.exit_code == 0 and not result.stderr
    assert result.duration_ms >= 0 and result.platform_sys
    assert not Path(result.command_argv[-1]).exists()
    rows = result.step_outcomes
    assert len(rows) == len(case.steps)
    assert all(row.ok and row.index == i and row.op == case.steps[i].op for i, row in enumerate(rows))
    assert json.loads(result.stdout) == [row.to_dict() for row in rows]
    assert rows[0].read_preview == "old"
    assert rows[8].read_preview == content
    assert rows[7].detail["size"] == len(content.encode())
    first, last = result.before_snapshot, result.after_snapshot
    assert set(first) == {"tmp", "ws", "ws/start", "ws/remove"}
    assert "ws/dir" not in last and "ws/remove" not in last
    assert first["ws/start"]["sha256"] != last["ws/start"]["sha256"]
    assert last["ws/start"]["sha256"] == hashlib.sha256(b"new").hexdigest()
    assert last["tmp/moved/s"]["symlink_target"] == "n"
    assert last["tmp/moved/n"] == last["ws/hard"]
    assert last["ws/hard"]["ino"] == rows[7].detail["ino"]
    roundtrip(result)


def test_errno_recovery_and_exclusive_create():
    case = example(steps=[
        TraceStep("open_write", "ws/file", content="no creation"),
        TraceStep("create_file", "ws/file", content="x" * 500),
        TraceStep("create_file", "ws/file", content="no overwrite"),
        TraceStep("stat", "ws/file/child"),
        TraceStep("open_read", "ws/file"),
        TraceStep("unlink", "ws/missing"),
        TraceStep("stat", "ws/file"),
    ])
    result = run_oracle_case(case, mode="unconfined_check")
    assert result.exit_code == 0
    rows = result.step_outcomes
    assert [row.errno_name for row in rows] == [
        "ENOENT", None, "EEXIST", "ENOTDIR", None, "ENOENT", None,
    ]
    assert all(row.error and not row.ok for row in rows if row.errno_name)
    assert rows[4].read_preview == "x" * 256
    assert rows[-1].detail["size"] == 500


def test_posix_operand_spelling_and_link_cycle():
    case = example(
        initial_entries=[
            InitialEntry("ws/file", "file", "text"),
            InitialEntry("ws/cycle", "symlink", target="cycle"),
        ],
        steps=[
            TraceStep("stat", "ws/file/"),
            TraceStep("stat", "{WS}/file/."),
            TraceStep("stat", "ws/cycle"),
            TraceStep("symlink", "ws/alias", target="{WS}/file/"),
            TraceStep("stat", "ws/alias"),
            TraceStep("stat", "{WS}/file"),
        ],
    )
    result = run_oracle_case(case, mode="unconfined_check")
    assert [row.errno_name for row in result.step_outcomes] == [
        "ENOTDIR", "ENOTDIR", "ELOOP", None, "ENOTDIR", None,
    ]
    assert result.after_snapshot["ws/alias"]["symlink_target"].endswith("/file/")


def test_local_check_ignores_backend_env():
    case = example(
        backend_spec=BackendExecSpec("sbpl", sbpl_profile="{WS}", extra_env={"NAME": "{TMP}"}),
        steps=[TraceStep("stat", "{WS}")],
    )
    result = run_oracle_case(case, mode="unconfined_check")
    assert result.backend == "unconfined" and result.rendered_spec is None
    assert result.step_outcomes[0].ok
    assert result.command_argv[0] == sys.executable


def test_batch_isolation_and_report():
    case = example(steps=[TraceStep("create_file", "ws/test")])
    results = run_batch([case, replace(case, case_id="case-b")], mode="unconfined_check")
    assert [row.case_id for row in results] == ["case-a", "case-b"]
    assert all(result.step_outcomes[0].ok for result in results)
    assert [OracleResult.from_dict(data) for data in json.loads(report_json(results))] == results
    assert results[0].command_argv != results[1].command_argv


@pytest.mark.parametrize("spec", [
    BackendExecSpec("sbpl", sbpl_profile="fixture {WS} {ROOT}"),
    BackendExecSpec("bwrap", bwrap_argv=["{WS}", "{AUX:data}", "a b"]),
    BackendExecSpec("landlock", landlock_config={
        "abi": 2, "handled_access_fs": ["READ_FILE", "REFER"],
        "rules": [{"path": "{WS}", "allowed_access": ["READ_FILE"]}],
    }),
    BackendExecSpec("unconfined"),
])
def test_preview_is_inert(spec, monkeypatch):
    def forbid(*args, **kwargs):
        pytest.fail("a preview must not create a process")

    monkeypatch.setattr(subprocess, "Popen", forbid)
    case = example(aux_roots=("tmp", "data"), backend_spec=spec,
                   steps=[TraceStep("create_file", "ws/absent")])
    result = run_oracle_case(case)
    assert result.mode == "dry_run" and result.backend == spec.backend
    assert result.before_snapshot == result.after_snapshot
    assert "ws/absent" not in result.after_snapshot
    assert result.exit_code is None and result.step_outcomes == []
    assert not result.stdout and not result.stderr
    assert result.fixture_root is None
    assert ("{WS}" not in report_json(result)) and ("{AUX:data}" not in report_json(result))
    preview = result.rendered_spec
    if spec.backend == "unconfined":
        assert result.command_argv[0] == sys.executable
    else:
        assert result.command_argv == []
    if spec.backend == "sbpl":
        assert preview.sbpl_profile.endswith("/root")
    elif spec.backend == "bwrap":
        ws, aux, arg = preview.bwrap_argv
        assert Path(ws).parent == Path(aux).parent and arg == "a b"
    elif spec.backend == "landlock":
        assert preview.landlock_config["handled_access_fs"] == 0x2004
        rule = preview.landlock_config["rules"][0]
        assert rule["path"].endswith("/root/ws") and rule["allowed_access"] == 4
    roundtrip(result)


@pytest.mark.parametrize("backend", ["sbpl", "bwrap", "landlock"])
def test_incomplete_description(backend):
    with pytest.raises(ValueError, match="requires"):
        run_oracle_case(example(backend_spec=BackendExecSpec(backend)))


@pytest.mark.parametrize("arch", ["x86_64", "aarch64"])
@pytest.mark.parametrize("abi,mask", [(1, 0x1FFF), (2, 0x3FFF), (3, 0x7FFF),
                                      (4, 0x7FFF), (5, 0xFFFF)])
def test_offline_layout_and_masks(arch, abi, mask):
    plan = ll.build_landlock_plan({"abi": abi, "arch": arch})
    assert plan == {"abi": abi, "arch": arch, "handled_access_fs": mask, "rules": []}
    assert ll.fs_mask_for_abi(abi) == mask
    assert ll.LANDLOCK_ACCESS_FS_REFER == 1 << 13
    assert ll.LANDLOCK_ACCESS_FS_TRUNCATE == 1 << 14
    assert ll.LANDLOCK_ACCESS_FS_IOCTL_DEV == 1 << 15
    if abi < 4:
        attr = ll.LandlockRulesetAttrV1(mask)
        assert ctypes.sizeof(attr) == 8
        assert bytes(attr) == struct.pack("<Q", mask)
    else:
        attr = ll.LandlockRulesetAttr(mask, 0)
        assert ctypes.sizeof(attr) == 16
        assert ll.LandlockRulesetAttr.handled_access_net.offset == 8
        assert bytes(attr) == struct.pack("<QQ", mask, 0)
    path_attr = ll.LandlockPathBeneathAttr(mask, -1)
    assert ctypes.sizeof(path_attr) == 12
    assert ll.LandlockPathBeneathAttr.parent_fd.offset == 8
    assert bytes(path_attr) == struct.pack("<Qi", mask, -1)


def test_symbolic_access_offline():
    rule = {"path": "/fixture/data", "allowed_access": ["LANDLOCK_ACCESS_FS_READ_FILE", "READ_DIR"]}
    plan = ll.build_landlock_plan({"rules": [rule]})
    assert "arch" not in plan
    assert plan["rules"] == [
        {"path": "/fixture/data", "allowed_access": 12},
    ]


@pytest.mark.parametrize("config", [
    {"abi": 0}, {"abi": 6}, {"abi": True}, {"arch": "unknown"},
    {"handled_access_fs": -1}, {"handled_access_fs": 0},
    {"abi": 1, "handled_access_fs": ["REFER"]},
    {"abi": 2, "handled_access_fs": ll.LANDLOCK_ACCESS_FS_TRUNCATE},
    {"abi": 4, "handled_access_fs": ["IOCTL_DEV"]},
    {"handled_access_fs": ["unknown"]},
    {"handled_access_fs": 1, "rules": [{"path": "/data", "allowed_access": 2}]},
    {"rules": [{"path": "relative", "allowed_access": 1}]},
    {"rules": [{"path": "/parent/../child", "allowed_access": 1}]},
    {"rules": [{"path": "/bad\0name", "allowed_access": 1}]},
    {"rules": [{"path": "/data", "allowed_access": 0}]},
    {"rules": [{"path": "/data"}]},
])
def test_invalid_offline_plan(config):
    with pytest.raises(ValueError):
        ll.build_landlock_plan(config)


def test_timeout_preserves_snapshot(monkeypatch):
    def timed_out(argv, **kwargs):
        assert kwargs["timeout"] == 0.5
        raise subprocess.TimeoutExpired(argv, 0.5, output=b"partial", stderr=b"driver")

    monkeypatch.setattr(subprocess, "run", timed_out)
    result = run_oracle_case(example(), mode="unconfined_check", timeout_s=0.5)
    assert result.exit_code == 124
    assert result.stdout == "partial" and "timed out" in result.stderr
    assert result.before_snapshot == result.after_snapshot
    assert result.step_outcomes == []


def cli(tmp_path, *args):
    return subprocess.run(
        [sys.executable, "-m", "sandbox_verify.oracle.cli", *map(str, args)],
        env={**os.environ, "TMPDIR": str(tmp_path)}, capture_output=True, text=True,
        timeout=10, check=False,
    )


@pytest.mark.parametrize("mode", ["dry_run", "unconfined_check"])
def test_cli_case(tmp_path, mode):
    case = example(steps=[TraceStep("create_file", "{WS}/note", content="π")])
    path = tmp_path / "case.json"
    path.write_text(json.dumps(case.to_dict()), encoding="utf-8")
    process = cli(tmp_path, "--case", path, "--mode", mode, "--keep-temp")
    assert process.returncode == 0, process.stderr
    result = OracleResult.from_dict(json.loads(process.stdout))
    assert result.mode == mode
    root = Path(result.fixture_root)
    assert root.is_relative_to(tmp_path.resolve())
    assert (root.parent / "replay.py").is_file()
    assert "ws/note" not in result.before_snapshot
    if mode == "dry_run":
        assert not (root / "ws/note").exists()
        assert result.step_outcomes == []
    else:
        assert (root / "ws/note").read_text(encoding="utf-8") == "π"
        assert result.step_outcomes[0].ok
        assert result.after_snapshot["ws/note"]["size"] == 2


@pytest.mark.parametrize("as_directory", [True, False])
def test_cli_batch_report(tmp_path, as_directory):
    cases = [example(case_id=name).to_dict() for name in ("one", "two")]
    output = tmp_path / "report.json"
    if as_directory:
        source = tmp_path
        output.write_text("old output", encoding="utf-8")
        for i in (1, 0):
            (source / f"{i}.json").write_text(json.dumps(cases[i]), encoding="utf-8")
    else:
        source = tmp_path / "cases.json"
        source.write_text(json.dumps(cases), encoding="utf-8")
    process = cli(tmp_path, "--batch", source, "--mode", "dry_run", "--out", output)
    assert process.returncode == 0 and not process.stdout, process.stderr
    data = json.loads(output.read_text(encoding="utf-8"))
    assert [r["case_id"] for r in data] == ["one", "two"]
    assert all(r["mode"] == "dry_run" and r["exit_code"] is None for r in data)


def test_cli_input_error(tmp_path):
    path = tmp_path / "case.json"
    path.write_text('{"case_id": "no-description"}', encoding="utf-8")
    process = cli(tmp_path, "--case", path, "--mode", "dry_run")
    assert process.returncode == 2 and "description" in process.stderr
    assert "Traceback" not in process.stderr


def test_cli_preserves_input_file(tmp_path):
    path = tmp_path / "case.json"
    data = json.dumps(example().to_dict())
    path.write_text(data, encoding="utf-8")
    alias = tmp_path / "alias.json"
    alias.symlink_to(path)
    process = cli(tmp_path, "--case", path, "--mode", "dry_run", "--out", alias)
    assert process.returncode == 2 and "overwrite" in process.stderr
    assert path.read_text(encoding="utf-8") == data
