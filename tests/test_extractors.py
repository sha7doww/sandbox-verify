"""Comprehensive test suite for sandbox policy parsers and 4 real target extractors.

All tests are strictly static/compiler-level — no `/usr/bin/sandbox-exec`,
`bwrap`, `ssh`, or `colima` processes are ever invoked.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re

import pytest

from sandbox_verify.extractors import (
    AccessFs,
    BwrapFlags,
    BwrapMountOp,
    BwrapParseError,
    CodexPolicyConfig,
    CodexWritableRootConfig,
    ExtractedLandlockProfile,
    GeminiCLIConfig,
    LandlockRule,
    LandlockSkippedPath,
    OpenShellPolicyConfig,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLModifier,
    SBPLParseError,
    SBPLRule,
    SandboxRuntimeConfig,
    SourceProvenance,
    TargetExtractionResult,
    compile_capability_free_baseline,
    extract_codex_linux,
    extract_codex_macos,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
    extract_openshell_baseline,
    extract_openshell_landlock,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
    parse_bwrap_argv,
    parse_bwrap_shell_command,
    parse_openshell_policy_yaml,
    parse_sbpl,
    parse_sbpl_file,
    seatbelt_regex_for_glob,
)


def _targets_root() -> Path:
    env_root = os.environ.get("SANDBOX_VERIFY_TARGETS_ROOT")
    if env_root:
        return Path(env_root)
    manifest_path = Path(__file__).resolve().parent.parent / "targets-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    return Path(manifest["targets_root"])


TARGETS_ROOT = _targets_root()


def _sbpl_filter_matches_path_for_unlink(flt: SBPLFilter, path: str) -> bool:
    """Evaluate whether an SBPL path filter matches `path` (directory target)."""
    if flt.kind in ("literal", "path"):
        return flt.value == path
    if flt.kind == "subpath":
        if flt.value is None:
            return False
        base = flt.value.rstrip("/") or "/"
        if base == "/":
            return path.startswith("/")
        return path == base or path.startswith(base + "/")
    if flt.kind == "regex":
        if flt.value is None:
            return False
        return re.search(flt.value, path) is not None
    if flt.kind == "require-all":
        path_children = [c for c in flt.children if c.kind != "vnode-type"]
        vnode_children = [c for c in flt.children if c.kind == "vnode-type"]
        if any(v.value not in ("DIRECTORY", None) for v in vnode_children):
            return False
        return all(_sbpl_filter_matches_path_for_unlink(c, path) for c in path_children)
    if flt.kind == "require-any":
        return any(_sbpl_filter_matches_path_for_unlink(c, path) for c in flt.children)
    if flt.kind == "require-not":
        return not all(_sbpl_filter_matches_path_for_unlink(c, path) for c in flt.children)
    return False


def _any_unlink_deny_matches_dir(profile: ParsedSBPLProfile, dir_path: str) -> bool:
    """Return True if any `(deny file-write-unlink ...)` rule matches directory `dir_path`."""
    for rule in profile.rules:
        if rule.action == "deny" and "file-write-unlink" in rule.operations:
            if any(_sbpl_filter_matches_path_for_unlink(f, dir_path) for f in rule.filters):
                return True
    return False


# ---------------------------------------------------------------------------
# 1. SBPL Parser Tests
# ---------------------------------------------------------------------------


class TestSBPLParser:
    def test_parses_all_real_codex_sbpl_files(self) -> None:
        sbpl_dir = TARGETS_ROOT / "codex" / "codex-rs" / "sandboxing" / "src"
        sbpl_files = sorted(sbpl_dir.glob("*.sbpl"))
        assert len(sbpl_files) >= 4, f"Expected >= 4 .sbpl files in {sbpl_dir}"

        for sbpl_path in sbpl_files:
            parsed = parse_sbpl_file(sbpl_path)
            assert len(parsed.rules) > 0, f"No rules parsed from {sbpl_path.name}"
            assert parsed.raw_profile == sbpl_path.read_text(encoding="utf-8")

        base = parse_sbpl_file(sbpl_dir / "seatbelt_base_policy.sbpl")
        assert base.version == 1
        assert base.default_action == "deny"
        # Multi-op rule: (allow file-read* file-write* file-ioctl (literal "/dev/ptmx"))
        ptmx_rules = [
            r
            for r in base.rules
            if "file-ioctl" in r.operations
            and any(f.kind == "literal" and f.value == "/dev/ptmx" for f in r.filters)
        ]
        assert len(ptmx_rules) == 1
        assert ptmx_rules[0].operations == ["file-read*", "file-write*", "file-ioctl"]

        # Verify require-all + vnode-type + regex literal #"..."
        ttys_rules = [
            r
            for r in base.rules
            if any(
                f.kind == "require-all"
                and any(c.kind == "regex" and c.is_regex_literal for c in f.children)
                for f in r.filters
            )
        ]
        assert len(ttys_rules) >= 1

        defaults = parse_sbpl_file(sbpl_dir / "seatbelt_read_only_platform_defaults.sbpl")
        # Multi-filter rule with literal + vnode-type DIRECTORY
        vol_rules = [
            r
            for r in defaults.rules
            if any(f.kind == "literal" and f.value == "/System/Volumes" for f in r.filters)
        ]
        assert len(vol_rules) == 1
        assert any(f.kind == "vnode-type" and f.value == "DIRECTORY" for f in vol_rules[0].filters)

    def test_parses_param_substitution_modifiers_and_conditionals(self) -> None:
        sample = r"""
        (version 1)
        ; Leading comment with escaped quote \" and parens (((
        (import "system.sb")
        (deny default (with message "TAG_1"))
        (allow file-write*
          (require-all
            (subpath (param "WRITABLE_ROOT_0"))
            (require-not (literal (param "WRITABLE_ROOT_0_EXCLUDED_0")))
            (require-not (regex #"^/ws/\.git(/.*)?$"))))
        (deny system-fcntl (fcntl-command 80 110))
        (if (defined? 'TIOCSTI)
          (deny file-ioctl (ioctl-command TIOCSTI) (with message "NO_TIOCSTI")))
        """
        parsed = parse_sbpl(
            sample,
            params={
                "WRITABLE_ROOT_0": "/ws",
                "WRITABLE_ROOT_0_EXCLUDED_0": "/ws/.git",
            },
        )
        assert parsed.version == 1
        assert parsed.imports == ["system.sb"]
        assert parsed.default_action == "deny"
        assert parsed.rules[0].modifiers == [
            SBPLModifier(kind="message", value="TAG_1", raw='(with message "TAG_1")')
        ]

        write_rule = parsed.rules[1]
        assert write_rule.action == "allow"
        assert write_rule.operations == ["file-write*"]
        req_all = write_rule.filters[0]
        assert req_all.kind == "require-all"
        assert req_all.children[0].kind == "subpath"
        assert req_all.children[0].value == "/ws"
        assert req_all.children[0].param_name == "WRITABLE_ROOT_0"
        assert req_all.children[1].kind == "require-not"
        assert req_all.children[1].children[0].value == "/ws/.git"
        assert req_all.children[1].children[0].param_name == "WRITABLE_ROOT_0_EXCLUDED_0"
        assert req_all.children[2].children[0].kind == "regex"
        assert req_all.children[2].children[0].is_regex_literal is True
        assert req_all.children[2].children[0].value == r"^/ws/\.git(/.*)?$"

        assert parsed.has_fcntl_deny({80, 110}) is True
        assert parsed.has_fcntl_deny({80, 999}) is False

        tiocsti_rule = parsed.rules[3]
        assert tiocsti_rule.condition == "(defined? 'TIOCSTI)"
        assert tiocsti_rule.operations == ["file-ioctl"]
        assert tiocsti_rule.filters[0].kind == "ioctl-command"
        assert tiocsti_rule.filters[0].value == "TIOCSTI"

    def test_aud15_parameter_vectors_keep_each_binding(self) -> None:
        from sandbox_verify.harden import render_sbpl
        from sandbox_verify.smt_verify import SymbolicFsSpec, verify_sbpl_non_vacuity

        text = '''(allow file-read-data
                      (require-all (literal (param "A") "/w/plain" (param "B"))
                                   (require-not (literal "/w/skip"))))
                  (deny system-fcntl (fcntl-command (param "C") 90 (param "D")))'''
        bindings = {"A": "/w/a", "B": "/w/b", "C": "80", "D": "110"}
        parsed = parse_sbpl(text, params=bindings)
        choices = parsed.rules[0].filters[0].children[0]
        assert choices.kind == "require-any"
        assert [(f.param_name, f.value) for f in choices.children] == [
            ("A", "/w/a"), (None, "/w/plain"), ("B", "/w/b"),
        ]
        assert parsed.has_fcntl_deny({80, 90, 110})
        assert ParsedSBPLProfile.from_dict(parsed.to_dict()) == parsed
        paths = ("/w/a", "/w/plain", "/w/b")
        spec = SymbolicFsSpec("/w", nodes=tuple((p, "file") for p in paths),
                              benign_read_paths=paths)
        rendered = parse_sbpl(render_sbpl(parsed), params=bindings)
        for profile in (parsed, rendered):
            assert verify_sbpl_non_vacuity(profile, spec).status == "SAT"
        for missing in ("A", "B", "C", "D"):
            partial = parse_sbpl(text, params={k: v for k, v in bindings.items() if k != missing})
            assert verify_sbpl_non_vacuity(partial, spec).status == "UNKNOWN"

    def test_aud15_multiple_parameter_expressions_and_modifiers(self) -> None:
        parsed = parse_sbpl(
            '(allow file-read* (subpath (param "A") (param "B")) '
            '(with message (param "FIRST") (param "LAST")))',
            params={"A": "/w/a", "B": "/w/b", "FIRST": "one", "LAST": "two"},
        )
        rule, = parsed.rules
        assert [f.value for f in rule.filters[0].children] == ["/w/a", "/w/b"]
        assert rule.modifiers[0].value == "one two"
        with pytest.raises(SBPLParseError):
            parse_sbpl('(allow file-read* (literal (param "A") (unknown)))')

    def test_rejects_malformed_sbpl(self) -> None:
        with pytest.raises(SBPLParseError):
            parse_sbpl("(version 1) (deny default")
        with pytest.raises(SBPLParseError):
            parse_sbpl('(allow file-read* (literal "/unterminated))')
        with pytest.raises(SBPLParseError):
            parse_sbpl("(version 1))")

    def test_raw_regex_literal_preserves_backslashes_verbatim(self) -> None:
        """macOS libsandbox #\"...\" unescapes only \\\", preserving \\ and \\\\ verbatim."""
        sample = (
            '(version 1)\n'
            '(deny file-read* (regex #"^/ws/\\.env$"))\n'
            '(deny file-read* (regex #"^/ws/\\\\.env$"))\n'
            '(deny file-read* (regex #"^/ws/quoted\\"name$"))\n'
            '(deny file-read* (regex "^/ws/\\\\.env$"))\n'
        )
        parsed = parse_sbpl(sample)
        f_single = parsed.rules[0].filters[0]
        f_double = parsed.rules[1].filters[0]
        f_quote = parsed.rules[2].filters[0]
        f_str_re = parsed.rules[3].filters[0]

        assert f_single.is_regex_literal is True and f_single.value == r"^/ws/\.env$"
        assert re.search(f_single.value, "/ws/.env") is not None
        assert re.search(f_single.value, "/ws/Xenv") is None

        # Raw #"^/ws/\\.env$" matches literal backslash + any char + env, NOT /ws/.env!
        assert f_double.is_regex_literal is True and f_double.value == r"^/ws/\\.env$"
        assert re.search(f_double.value, "/ws/.env") is None
        assert re.search(f_double.value, "/ws/\\Xenv") is not None

        assert f_quote.is_regex_literal is True and f_quote.value == '^/ws/quoted"name$'

        # Regular Scheme string "..." (without #) DOES unescape \\ -> \ (sandbox-runtime dialect)
        assert f_str_re.is_regex_literal is False and f_str_re.value == r"^/ws/\.env$"
        assert re.search(f_str_re.value, "/ws/.env") is not None


# ---------------------------------------------------------------------------
# 2. Bubblewrap Argv Parser Tests
# ---------------------------------------------------------------------------


class TestBwrapParser:
    def test_parses_all_mount_ops_flags_and_preserves_order(self) -> None:
        argv = [
            "/usr/bin/bwrap",
            "--unshare-all",
            "--share-net",
            "--die-with-parent",
            "--new-session",
            "--clearenv",
            "--setenv",
            "FOO",
            "bar",
            "--unsetenv",
            "SECRET",
            "--chdir",
            "/ws",
            "--uid",
            "1000",
            "--gid",
            "1000",
            "--seccomp",
            "9",
            "--cap-drop",
            "ALL",
            "--ro-bind",
            "/",
            "/",
            "--dev",
            "/dev",
            "--proc",
            "/proc",
            "--mqueue",
            "/dev/mqueue",
            "--size",
            "65536",
            "--perms",
            "0755",
            "--tmpfs",
            "/tmp",
            "--bind",
            "/ws",
            "/ws",
            "--dev-bind",
            "/dev/dri",
            "/dev/dri",
            "--ro-bind-try",
            "/opt",
            "/opt",
            "--bind-try",
            "/cache",
            "/cache",
            "--dir",
            "/ws/sub",
            "--symlink",
            "/dev/null",
            "/ws/blocked_link",
            "--file",
            "7",
            "/ws/cfg",
            "--bind-data",
            "8",
            "/ws/rwdata",
            "--perms",
            "0444",
            "--ro-bind-data",
            "10",
            "/ws/rodata",
            "--remount-ro",
            "/tmp",
            "--",
            "/bin/sh",
            "-c",
            "echo ok",
        ]
        parsed = parse_bwrap_argv(argv)
        assert parsed.binary == "/usr/bin/bwrap"
        assert parsed.flags.unshare_all is True
        assert parsed.flags.share_net is True
        assert parsed.flags.die_with_parent is True
        assert parsed.flags.new_session is True
        assert parsed.flags.clearenv is True
        assert parsed.flags.setenv == [("FOO", "bar")]
        assert parsed.flags.unsetenv == ["SECRET"]
        assert parsed.flags.chdir == "/ws"
        assert parsed.flags.uid == 1000
        assert parsed.flags.gid == 1000
        assert parsed.flags.seccomp_fds == ["9"]
        assert parsed.flags.cap_drop == ["ALL"]
        assert parsed.command == ["/bin/sh", "-c", "echo ok"]

        ops = [(m.order, m.op, m.src, m.dest, m.perms, m.size) for m in parsed.mounts]
        assert ops == [
            (0, "--ro-bind", "/", "/", None, None),
            (1, "--dev", None, "/dev", None, None),
            (2, "--proc", None, "/proc", None, None),
            (3, "--mqueue", None, "/dev/mqueue", None, None),
            (4, "--tmpfs", None, "/tmp", "0755", 65536),
            (5, "--bind", "/ws", "/ws", None, None),
            (6, "--dev-bind", "/dev/dri", "/dev/dri", None, None),
            (7, "--ro-bind-try", "/opt", "/opt", None, None),
            (8, "--bind-try", "/cache", "/cache", None, None),
            (9, "--dir", None, "/ws/sub", None, None),
            (10, "--symlink", "/dev/null", "/ws/blocked_link", None, None),
            (11, "--file", "7", "/ws/cfg", None, None),
            (12, "--bind-data", "8", "/ws/rwdata", None, None),
            (13, "--ro-bind-data", "10", "/ws/rodata", "0444", None),
            (14, "--remount-ro", None, "/tmp", None, None),
        ]
        assert parsed.mounts[0].is_readonly is True
        assert parsed.mounts[5].is_readonly is False
        assert parsed.mounts[7].is_try is True
        assert parsed.mounts[13].is_readonly is True
        assert parsed.mounts[14].is_readonly is True

    def test_aud15_unknown_flags_preserve_mounts_and_command(self) -> None:
        argv = ["bwrap", "--future", "one", "two", "--ro-bind", "/", "/",
                "--unknown", "--bind", "/w", "/w", "--other=3", "--", "tool", "--bind"]
        parsed = parse_bwrap_argv(argv)
        assert parsed.raw_argv == argv and parsed.command == ["tool", "--bind"]
        assert [(m.op, m.src, m.dest) for m in parsed.mounts] == [
            ("--ro-bind", "/", "/"), ("--bind", "/w", "/w"),
        ]
        assert parsed.flags.extra_flags == [
            ("--future", ["one", "two"]), ("--unknown", []), ("--other=3", []),
        ]
        diagnostics = parsed.to_dict()["diagnostics"]
        assert [(d["code"], d["flag"], d["index"]) for d in diagnostics] == [
            ("unknown_flag", "--future", 1), ("unknown_flag", "--unknown", 7),
            ("unknown_flag", "--other=3", 11),
        ]
        assert diagnostics[0]["possible_operands"] == ["one", "two"]
        assert ParsedBwrapProfile.from_dict(parsed.to_dict()).flags == parsed.flags
        assert type(parsed).from_dict(json.loads(json.dumps(parsed.to_dict()))) == parsed

    @pytest.mark.parametrize("argv", [
        ["--size", "4096"], ["--perms", "0755", "--", "tool"],
        ["--perms", "0755", "--perms", "0600", "--tmpfs", "/w"],
        ["--bind", "/w", "--tmpfs", "/tmp"],
    ])
    def test_aud15_dangling_or_truncated_mount(self, argv) -> None:
        with pytest.raises(BwrapParseError):
            parse_bwrap_argv(argv)

    def test_shell_command_and_truncated_error(self) -> None:
        parsed = parse_bwrap_shell_command(
            "env FOO=1 bwrap --new-session --ro-bind / / -- /bin/sh -c 'echo hi'"
        )
        assert parsed.flags.new_session is True
        assert len(parsed.mounts) == 1
        assert parsed.command == ["/bin/sh", "-c", "echo hi"]

        with pytest.raises(BwrapParseError):
            parse_bwrap_argv(["bwrap", "--ro-bind", "/only-one-arg"])


# ---------------------------------------------------------------------------
# 3. Real Target Extractor Tests: anthropics/sandbox-runtime (Node invocation)
# ---------------------------------------------------------------------------


class TestSandboxRuntimeExtractor:
    def test_macos_real_node_sbpl_captures_glob_unlink_gaps_and_missing_fcntl(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "workspace"
        sub = ws / "sub"
        (sub / ".git" / "hooks").mkdir(parents=True)
        (sub / ".env").write_text("SECRET=live-test\n", encoding="utf-8")
        second_root = tmp_path / "scratch"
        second_root.mkdir()

        ws_real = str(ws.resolve())
        sub_real = str(sub.resolve())
        second_real = str(second_root.resolve())

        result = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_real,
                read_deny_only=[f"{ws_real}/**/.env"],
                write_allow_only=[ws_real, second_real],
                write_deny_within_allow=[],
                needs_network_restriction=False,
            )
        )

        assert result.target == "sandbox-runtime"
        assert result.backend == "sbpl"
        assert result.extraction_method == "node-dist-invocation"
        assert result.commit_sha.startswith("49abe53")
        assert result.sbpl is not None
        assert result.sbpl.version == 1
        assert result.sbpl.default_action == "deny"

        # (a) moveBlockingFilters pins baseDir (ws_real) and its ancestors,
        #     but OMITS intermediate **/-matched directory `ws/sub` and `ws/sub/.git`!
        assert _any_unlink_deny_matches_dir(result.sbpl, ws_real) is True
        assert _any_unlink_deny_matches_dir(result.sbpl, str(Path(ws_real).parent)) is True
        assert _any_unlink_deny_matches_dir(result.sbpl, sub_real) is False
        assert _any_unlink_deny_matches_dir(result.sbpl, f"{sub_real}/.git") is False

        # (b) generateReadDenyUnlinkRules emits a regex deny for **/.env itself,
        #     but OMITS intermediate **/-matched directory `ws/sub`!
        read_unlink_rules = [
            r
            for r in result.sbpl.rules
            if r.action == "deny"
            and r.operations == ["file-write-unlink"]
            and any(f.kind == "regex" and ".env" in (f.value or "") for f in r.filters)
        ]
        assert len(read_unlink_rules) >= 1
        assert _any_unlink_deny_matches_dir(result.sbpl, sub_real) is False

        # (c) sandbox-runtime emits NO `(deny system-fcntl (fcntl-command 80 110))`
        assert result.sbpl.has_fcntl_deny({80, 110}) is False

    def test_macos_real_node_sbpl_with_network_and_pty_parses_cleanly(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "workspace"
        ws.mkdir()
        ws_real = str(ws.resolve())
        result = extract_sandbox_runtime_macos(
            SandboxRuntimeConfig(
                workspace=ws_real,
                write_allow_only=[ws_real],
                needs_network_restriction=True,
                http_proxy_port=8080,
                socks_proxy_port=1080,
                allow_pty=True,
            )
        )
        assert result.sbpl is not None
        assert any(
            r.action == "allow" and "pseudo-tty" in r.operations
            for r in result.sbpl.rules
        )
        assert any(
            r.action == "allow"
            and "network-outbound" in r.operations
            and any("localhost:8080" in (f.raw or "") for f in r.filters)
            for r in result.sbpl.rules
        )

    def test_linux_real_node_bwrap_mounts(self, tmp_path: Path) -> None:
        ws = tmp_path / "workspace"
        sub = ws / "sub"
        (sub / ".git" / "hooks").mkdir(parents=True)
        (sub / ".git" / "config").write_text("[core]\n", encoding="utf-8")
        (sub / ".env").write_text("SECRET=linux-test\n", encoding="utf-8")
        ws_real = str(ws.resolve())
        env_real = str((sub / ".env").resolve())

        # When sub/.git/hooks is empty, ripgrep --files finds sub/.git/config but NOT empty sub/.git/hooks
        empty_hooks_res = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=ws_real,
                read_deny_only=[env_real],
                write_allow_only=[ws_real],
                write_deny_within_allow=[],
                needs_network_restriction=False,
                allow_all_unix_sockets=True,
                enable_weaker_nested_sandbox=False,
            )
        )
        assert empty_hooks_res.bwrap is not None
        assert empty_hooks_res.bwrap.mounts_for_dest(f"{ws_real}/sub/.git/config")
        assert empty_hooks_res.bwrap.mounts_for_dest(f"{ws_real}/sub/.git/hooks") == []

        # Once a file exists inside sub/.git/hooks, ripgrep discovers and ro-binds sub/.git/hooks
        (sub / ".git" / "hooks" / "pre-commit").write_text("#!/bin/sh\n", encoding="utf-8")
        result = extract_sandbox_runtime_linux(
            SandboxRuntimeConfig(
                workspace=ws_real,
                read_deny_only=[env_real],
                write_allow_only=[ws_real],
                write_deny_within_allow=[],
                needs_network_restriction=False,
                allow_all_unix_sockets=True,
                enable_weaker_nested_sandbox=False,
            )
        )

        assert result.target == "sandbox-runtime"
        assert result.backend == "bwrap"
        assert result.extraction_method == "node-dist-invocation"
        assert result.bwrap is not None

        bwrap = result.bwrap
        assert bwrap.flags.new_session is True
        assert bwrap.flags.die_with_parent is True
        assert bwrap.flags.unshare_pid is True
        assert bwrap.flags.unshare_user is True
        assert "ALL" in bwrap.flags.cap_drop

        # Verify real ordered mounts emitted by sandbox-runtime's JS
        ro_root = [m for m in bwrap.mounts if m.op == "--ro-bind" and m.dest == "/"]
        ws_bind = [m for m in bwrap.mounts if m.op == "--bind" and m.dest == ws_real]
        env_mask = [
            m
            for m in bwrap.mounts
            if m.op == "--ro-bind" and m.src == "/dev/null" and m.dest == env_real
        ]
        hooks_mask = [
            m
            for m in bwrap.mounts
            if m.op == "--ro-bind" and m.dest == f"{ws_real}/sub/.git/hooks"
        ]
        config_mask = [
            m
            for m in bwrap.mounts
            if m.op == "--ro-bind" and m.dest == f"{ws_real}/sub/.git/config"
        ]
        assert ro_root and ws_bind and env_mask and hooks_mask and config_mask
        assert ro_root[0].order < ws_bind[0].order < env_mask[0].order
        assert ws_bind[0].order < hooks_mask[0].order
        assert ws_bind[0].order < config_mask[0].order
        assert any(m.op == "--dev" and m.dest == "/dev" for m in bwrap.mounts)
        assert any(m.op == "--proc" and m.dest == "/proc" for m in bwrap.mounts)


# ---------------------------------------------------------------------------
# 4. Real Target Extractor Tests: google-gemini/gemini-cli
# ---------------------------------------------------------------------------


class TestGeminiCLIExtractor:
    def test_macos_sbpl_precedence_inversion_and_zero_unlink_denies(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / "sub").mkdir()
        (ws / "sub" / ".env").write_text("API_KEY=gem\n", encoding="utf-8")
        ws_str = str(ws.resolve())
        custom_tmp = str((tmp_path / "tmpdir").resolve())
        Path(custom_tmp).mkdir()

        result = extract_gemini_cli_macos(
            GeminiCLIConfig(
                workspace=ws_str,
                workspace_write=True,
                policy_read=[ws_str],
                policy_write=[f"{ws_str}/sub"],
                tmpdir=custom_tmp,
            )
        )

        assert result.target == "gemini-cli"
        assert result.backend == "sbpl"
        assert result.commit_sha.startswith("84cf74b")
        assert result.sbpl is not None
        sbpl = result.sbpl
        assert sbpl.version == 1
        assert sbpl.default_action == "deny"
        assert "system.sb" in sbpl.imports

        # Zero ancestor file-write-unlink denies emitted anywhere in profile
        unlink_denies = [
            r for r in sbpl.rules if r.action == "deny" and "file-write-unlink" in r.operations
        ]
        assert unlink_denies == []

        # os.tmpdir() granted read/write
        tmp_allows = [
            r
            for r in sbpl.rules
            if r.action == "allow"
            and "file-write*" in r.operations
            and any(f.kind == "subpath" and f.value == custom_tmp for f in r.filters)
        ]
        assert len(tmp_allows) >= 1

        # Precedence inversion: policyRead and policyWrite emitted AFTER SECRET_FILES!
        secret_deny_orders = [
            r.order
            for r in sbpl.rules
            if r.action == "deny"
            and "file-read*" in r.operations
            and any(f.kind == "regex" and ".env" in (f.value or "") for f in r.filters)
        ]
        policy_read_orders = [
            r.order
            for r in sbpl.rules
            if r.action == "allow"
            and r.operations == ["file-read*"]
            and any(f.kind == "subpath" and f.value == ws_str for f in r.filters)
        ]
        policy_write_orders = [
            r.order
            for r in sbpl.rules
            if r.action == "allow"
            and r.operations == ["file-read*", "file-write*"]
            and any(f.kind == "subpath" and f.value == f"{ws_str}/sub" for f in r.filters)
        ]
        assert secret_deny_orders and policy_read_orders and policy_write_orders
        assert max(policy_read_orders) > max(secret_deny_orders)
        assert max(policy_write_orders) > max(secret_deny_orders)

        # GEM-10: baseProfile.ts template literal decodes to single backslash (\.docker/run/),
        # while seatbeltArgsBuilder.ts:219,223 double-escapes SECRET_FILES (\\.env) inside #"...".
        docker_regexes = [
            f.value
            for r in sbpl.rules
            for f in r.all_filters()
            if f.kind == "regex" and f.is_regex_literal and "docker/run/" in (f.value or "")
        ]
        assert docker_regexes and all(r"\.docker/run/" in pat and r"\\.docker" not in pat for pat in docker_regexes)

        env_regexes = [
            f.value
            for r in sbpl.rules
            if r.action == "deny" and "file-read*" in r.operations
            for f in r.all_filters()
            if f.kind == "regex" and f.is_regex_literal and ".env" in (f.value or "")
        ]
        assert env_regexes
        assert all(r"\\.env" in pat for pat in env_regexes)
        assert all(re.search(pat, f"{ws_str}/.env") is None for pat in env_regexes)
        assert all(re.search(pat, f"{ws_str}/sub/.env") is None for pat in env_regexes)

    def test_linux_bwrap_maxdepth_mask_bind_widening_skip_and_sort(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        # Depth 1, 2, 3, and 4 .env files
        (ws / ".env").write_text("D1=1\n", encoding="utf-8")
        (ws / "a" / "b").mkdir(parents=True)
        (ws / "a" / "b" / ".env").write_text("D3=1\n", encoding="utf-8")
        (ws / "a" / "b" / "c").mkdir(parents=True)
        (ws / "a" / "b" / "c" / ".env").write_text("D4_LEAK=1\n", encoding="utf-8")

        parent_of_missing = tmp_path / "external_dir"
        parent_of_missing.mkdir()
        missing_allowed = str((parent_of_missing / "not_created_yet.txt").resolve())
        missing_forbidden = str((ws / "future_secret.key").resolve())
        existing_forbidden_dir = ws / "blocked_dir"
        existing_forbidden_dir.mkdir()

        ws_str = str(ws.resolve())
        mask_path = "/tmp/gemini-mask"

        result = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_str,
                workspace_write=True,
                policy_allowed=[missing_allowed],
                policy_read=[ws_str],
                forbidden=[missing_forbidden, str(existing_forbidden_dir.resolve())],
                mask_file_path=mask_path,
                is_read_only_command=False,
                command=["/bin/sh", "-c", "true"],
            )
        )

        assert result.target == "gemini-cli"
        assert result.backend == "bwrap"
        assert result.bwrap is not None
        bwrap = result.bwrap

        # 1. -maxdepth 3: depth 1 & depth 3 .env masked, depth 4 .env MISSED
        masked_dests = {m.dest for m in bwrap.mounts if m.src == mask_path}
        assert f"{ws_str}/.env" in masked_dests
        assert f"{ws_str}/a/b/.env" in masked_dests
        assert f"{ws_str}/a/b/c/.env" not in masked_dests

        # 2. Writable `--bind` (NOT `--ro-bind`) used for maskFilePath!
        env_mounts = bwrap.mounts_for_dest(f"{ws_str}/.env")
        assert len(env_mounts) == 1
        assert env_mounts[0].op == "--bind"
        assert env_mounts[0].src == mask_path
        assert env_mounts[0].is_readonly is False

        # 3. Non-existent policyAllowed widens write mount to entire dirname(allowedPath)
        widened = bwrap.mounts_for_dest(str(parent_of_missing.resolve()))
        assert any(m.op == "--bind-try" for m in widened)
        assert bwrap.mounts_for_dest(missing_allowed) == []

        # 4. Non-existent forbidden path skipped completely
        assert bwrap.mounts_for_dest(missing_forbidden) == []
        assert missing_forbidden in result.metadata["skipped_missing_forbidden"]
        # Existing forbidden directory mounted with --tmpfs + --remount-ro
        fdir_mounts = bwrap.mounts_for_dest(str(existing_forbidden_dir.resolve()))
        assert [m.op for m in fdir_mounts] == ["--tmpfs", "--remount-ro"]

        # 5. All user/policy mounts after the 4 fixed base mounts are sorted by dest.length
        # Base mounts are indexes 0..3: /, /dev, /proc, /tmp
        dynamic_mounts = bwrap.mounts[4:]
        dest_lengths = [len(m.dest) for m in dynamic_mounts]
        assert dest_lengths == sorted(dest_lengths)

        # Read-only command uses --ro-bind-try for widened non-existent policyAllowed
        ro_res = extract_gemini_cli_linux(
            GeminiCLIConfig(
                workspace=ws_str,
                workspace_write=False,
                policy_allowed=[missing_allowed],
                is_read_only_command=True,
            )
        )
        assert ro_res.bwrap is not None
        widened_ro = ro_res.bwrap.mounts_for_dest(str(parent_of_missing.resolve()))
        assert any(m.op == "--ro-bind-try" for m in widened_ro)


# ---------------------------------------------------------------------------
# 5. Real Target Extractor Tests: openai/codex
# ---------------------------------------------------------------------------


class TestCodexExtractor:
    def test_macos_sbpl_fcntl_param_expansion_and_brace_glob_ancestors(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / ".codex").mkdir(parents=True)
        ws_str = str(ws.resolve())

        brace_pattern = "/repo/{private/nested,other/sub}/secret"
        result = extract_codex_macos(
            CodexPolicyConfig(
                cwd=ws_str,
                writable_roots=[CodexWritableRootConfig(root=ws_str)],
                unreadable_globs=[brace_pattern],
                has_full_disk_read_access=True,
                has_full_disk_write_access=False,
            )
        )

        assert result.target == "codex"
        assert result.backend == "sbpl"
        assert result.commit_sha.startswith("ad29dc1")
        assert result.sbpl is not None
        sbpl = result.sbpl

        # 1. Explicit `(deny system-fcntl (fcntl-command 80 110))` present
        assert sbpl.has_fcntl_deny({80, 110}) is True

        # 2. `(param "WRITABLE_ROOT_0")` and `.git`/`.codex` exclusions expanded
        assert result.metadata["params"]["WRITABLE_ROOT_0"] == ws_str
        write_rules = [
            r
            for r in sbpl.rules
            if r.action == "allow" and r.operations == ["file-write*"]
        ]
        assert len(write_rules) == 1
        all_write_filters = write_rules[0].all_filters()
        assert any(
            f.kind == "subpath" and f.value == ws_str and f.param_name == "WRITABLE_ROOT_0"
            for f in all_write_filters
        )
        excluded_paths = {
            f.value
            for f in all_write_filters
            if f.kind in ("literal", "subpath")
            and f.param_name is not None
            and "EXCLUDED" in f.param_name
        }
        assert f"{ws_str}/.git" in excluded_paths
        assert f"{ws_str}/.codex" in excluded_paths

        # 3. Faithful brace-glob ancestor split from pinned `seatbelt.rs:548-629`:
        #    `Path::new(pattern).ancestors().skip(1)` splits lexically on `/` BEFORE brace
        #    expansion, producing partial brace ancestors:
        #      - `/repo/{private/nested,other/sub}` -> `^/repo/(private/nested|other/sub)$`
        #      - `/repo/{private/nested,other`     -> `^/repo/(private/nested|other)$`
        #      - `/repo/{private`                  -> `^/repo/(private)$`
        #    and `seatbelt.rs:627-629` closes open `alternate_depth` groups with `)`.
        #    Therefore, at pinned commit ad29dc19 (see also `seatbelt_tests.rs:1094`),
        #    `/repo/private` IS matched by `^/repo/(private)$` (correcting the unexecuted
        #    Day-0 hypothesis that `/repo/private` was dropped).
        glob_info = result.metadata["unreadable_glob_analysis"][0]
        lexical_ancestors = [a["lexical_ancestor"] for a in glob_info["ancestors"]]
        compiled_regexes = [a["compiled_regex"] for a in glob_info["ancestors"]]
        assert lexical_ancestors == [
            "/repo/{private/nested,other/sub}",
            "/repo/{private/nested,other",
            "/repo/{private",
            "/repo",
            "/",
        ]
        assert compiled_regexes == [
            r"^/repo/(private/nested|other/sub)$",
            r"^/repo/(private/nested|other)$",
            r"^/repo/(private)$",
            r"^/repo$",
            r"^/$",
        ]
        assert _any_unlink_deny_matches_dir(sbpl, "/repo/private") is True
        assert _any_unlink_deny_matches_dir(sbpl, "/repo/private/nested") is True
        assert _any_unlink_deny_matches_dir(sbpl, "/repo/other") is True
        assert _any_unlink_deny_matches_dir(sbpl, "/repo/other/sub") is True

        # Verify unit-level regex parity with `seatbelt_tests.rs:1054,1067,1083,1095`
        assert seatbelt_regex_for_glob("/tmp/repo/**/*.env", subtree=True) == r"^/tmp/repo/(.*/)?[^/]*\.env$"
        assert seatbelt_regex_for_glob("/tmp/repo/{private", subtree=False) == r"^/tmp/repo/(private)$"

    def test_linux_bwrap_mounts_and_brace_glob_split_divergence(
        self, tmp_path: Path
    ) -> None:
        ws = tmp_path / "repo"
        (ws / ".git").mkdir(parents=True)
        (ws / "sub").mkdir()
        env_file = ws / "sub" / "secret.env"
        env_file.write_text("TOKEN=1\n", encoding="utf-8")
        ws_str = str(ws.resolve())
        env_str = str(env_file.resolve())

        brace_only = f"{ws_str}/{{private/nested,other/sub}}/secret"
        wildcard_glob = f"{ws_str}/**/*.env"

        result = extract_codex_linux(
            CodexPolicyConfig(
                cwd=ws_str,
                writable_roots=[CodexWritableRootConfig(root=ws_str)],
                unreadable_globs=[wildcard_glob, brace_only],
                has_full_disk_read_access=True,
                has_full_disk_write_access=False,
                network_mode="isolated",
                command=["/bin/sh", "-c", "true"],
            )
        )

        assert result.target == "codex"
        assert result.backend == "bwrap"
        assert result.bwrap is not None
        bwrap = result.bwrap

        assert bwrap.flags.new_session is True
        assert bwrap.flags.die_with_parent is True
        assert bwrap.flags.unshare_user is True
        assert bwrap.flags.unshare_ipc is True
        assert bwrap.flags.unshare_pid is True
        assert bwrap.flags.unshare_net is True
        assert bwrap.flags.cap_drop == ["ALL"]

        # Root ro-bind -> workspace bind -> .git ro-bind + missing .codex tmpfs seal -> secret.env mask
        ro_root = bwrap.mounts_for_dest("/")[0]
        ws_bind = bwrap.mounts_for_dest(ws_str)[0]
        git_ro = bwrap.mounts_for_dest(f"{ws_str}/.git")[0]
        codex_missing = bwrap.mounts_for_dest(f"{ws_str}/.codex")
        env_mask = bwrap.mounts_for_dest(env_str)[0]

        assert ro_root.op == "--ro-bind"
        assert ws_bind.op == "--bind"
        assert git_ro.op == "--ro-bind"
        assert [m.op for m in codex_missing] == ["--tmpfs", "--remount-ro"]
        assert codex_missing[0].perms == "555"
        assert env_mask.op == "--ro-bind-data"
        assert env_mask.perms == "000"
        assert ro_root.order < ws_bind.order < git_ro.order < env_mask.order

        # Real macOS-vs-Linux divergence in pinned codex (`linux-sandbox/src/bwrap.rs:1647`):
        # `split_glob_pattern` only recognizes `*`, `?`, `[`, `]` and rejects brace-only globs!
        assert brace_only in result.metadata["rejected_linux_globs"]
        assert env_str in result.metadata["expanded_unreadable_glob_matches"]

    def test_split_restricted_read_mode_macos_and_linux(self, tmp_path: Path) -> None:
        ws = tmp_path / "repo"
        ws.mkdir()
        ws_str = str(ws.resolve())

        mac_res = extract_codex_macos(
            CodexPolicyConfig(
                cwd=ws_str,
                readable_roots=[ws_str],
                writable_roots=[CodexWritableRootConfig(root=ws_str)],
                has_full_disk_read_access=False,
                has_full_disk_write_access=False,
                include_platform_defaults=True,
                network_enabled=True,
                profile_kind="inherited_terminal",
            )
        )
        assert mac_res.sbpl is not None
        assert mac_res.sbpl.has_fcntl_deny({80, 110}) is True
        assert any(
            r.action == "deny" and "file-ioctl" in r.operations
            for r in mac_res.sbpl.rules
        )
        assert mac_res.metadata["params"]["READABLE_ROOT_0"] == ws_str

        lin_res = extract_codex_linux(
            CodexPolicyConfig(
                cwd=ws_str,
                readable_roots=[ws_str],
                writable_roots=[CodexWritableRootConfig(root=ws_str)],
                has_full_disk_read_access=False,
                has_full_disk_write_access=False,
                include_platform_defaults=False,
                network_mode="proxy_only",
            )
        )
        assert lin_res.bwrap is not None
        assert lin_res.bwrap.mounts[0].op == "--tmpfs"
        assert lin_res.bwrap.mounts[0].dest == "/"
        assert any(m.op == "--remount-ro" and m.dest == "/" for m in lin_res.bwrap.mounts)
        assert lin_res.bwrap.flags.unshare_net is True


# ---------------------------------------------------------------------------
# 6. Real Target Extractor Tests: ai-openshell/openshell (Landlock)
# ---------------------------------------------------------------------------


class TestOpenShellLandlockExtractor:
    def test_extracts_abi_v3_bitmasks_refer_flag_and_nonexistent_drops(
        self, tmp_path: Path
    ) -> None:
        ro_dir = tmp_path / "ro_dir"
        rw_dir = tmp_path / "rw_dir"
        rw_file = tmp_path / "single.txt"
        ro_dir.mkdir()
        rw_dir.mkdir()
        rw_file.write_text("hello", encoding="utf-8")
        missing_path = str((tmp_path / "does_not_exist").resolve())

        yaml_policy = f"""
version: 1
filesystem_policy:
  include_workdir: true
  read_only:
    - "{ro_dir.resolve()}"
    - "{missing_path}"
  read_write:
    - "{rw_file.resolve()}"
landlock:
  compatibility: best_effort
"""
        cfg = parse_openshell_policy_yaml(
            yaml_policy,
            workdir=str(rw_dir.resolve()),
        )
        result = extract_openshell_landlock(cfg)

        assert result.target == "openshell"
        assert result.backend == "landlock"
        assert result.commit_sha.startswith("cc422a5")
        assert result.landlock is not None
        ll = result.landlock

        assert ll.abi_version == 3
        assert ll.compatibility == "best_effort"
        assert ll.enforced is True
        assert ll.fatal_error is None
        # ABI v3 handled mask = 0x7fff (includes REFER and TRUNCATE, excludes ABI v5 IOCTL_DEV)
        assert ll.handled_access == AccessFs.from_all(3)
        assert ll.handled_access_fs == 0x7FFF
        assert AccessFs.REFER in ll.handled_access
        assert AccessFs.TRUNCATE in ll.handled_access
        assert AccessFs.IOCTL_DEV not in ll.handled_access

        rules_by_path = {r.resolved_path: r for r in ll.rules}
        ro_rule = rules_by_path[str(ro_dir.resolve())]
        rw_dir_rule = rules_by_path[str(rw_dir.resolve())]
        rw_file_rule = rules_by_path[str(rw_file.resolve())]

        # read_only dir gets EXECUTE | READ_FILE | READ_DIR (no WRITE, no REFER, no TRUNCATE)
        assert ro_rule.access == AccessFs.from_read(3)
        assert AccessFs.REFER not in ro_rule.access
        assert AccessFs.TRUNCATE not in ro_rule.access

        # read_write dir (added via include_workdir) gets full ABI v3 including REFER + TRUNCATE
        assert rw_dir_rule.access == AccessFs.from_all(3)
        assert AccessFs.REFER in rw_dir_rule.access
        assert AccessFs.TRUNCATE in rw_dir_rule.access

        # read_write regular file is tailored with AccessFs::from_file(ABI::V3) (no REFER/READ_DIR!)
        assert rw_file_rule.target_kind == "file"
        assert rw_file_rule.access == AccessFs.from_file(3)
        assert AccessFs.REFER not in rw_file_rule.access
        assert AccessFs.TRUNCATE in rw_file_rule.access

        # Non-existent path is silently dropped in best_effort mode
        assert len(ll.skipped_paths) == 1
        assert ll.skipped_paths[0].configured_path == missing_path
        assert ll.skipped_paths[0].reason == "not_found"
        assert ll.skipped_paths[0].fatal is False

    def test_hard_requirement_missing_path_and_mutable_symlink_fatal(
        self, tmp_path: Path
    ) -> None:
        existing = tmp_path / "ok"
        existing.mkdir()
        missing = str((tmp_path / "absent").resolve())

        # Privileged + hard_requirement fails on non-existent target
        hard_res = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[str(existing.resolve()), missing],
                include_workdir=False,
                compatibility="hard_requirement",
                path_open_mode="privileged",
            )
        )
        assert hard_res.landlock is not None
        assert hard_res.landlock.enforced is False
        assert hard_res.landlock.fatal_error is not None
        assert hard_res.landlock.skipped_paths[0].reason == "not_found"
        assert hard_res.landlock.skipped_paths[0].fatal is True

        # Mutable-ancestor symlink is ALWAYS fatal, even in best_effort mode!
        target_dir = tmp_path / "real_target"
        target_dir.mkdir()
        link_path = tmp_path / "mutable_link"
        link_path.symlink_to(target_dir)

        sym_res = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[str(link_path)],
                include_workdir=False,
                compatibility="best_effort",
                path_open_mode="privileged",
            )
        )
        assert sym_res.landlock is not None
        assert sym_res.landlock.enforced is False
        assert sym_res.landlock.fatal_error is not None
        assert sym_res.landlock.skipped_paths[0].reason == "unsafe_symlink"
        assert sym_res.landlock.skipped_paths[0].fatal is True

        # Symlink beneath immutable directories IS allowed and followed to target inode
        immutable_ancestors: set[str] = {"/"}
        cur = Path(str(link_path.resolve())).parent
        for anc in [link_path.parent, *link_path.parent.parents]:
            immutable_ancestors.add(str(anc))
            immutable_ancestors.add(str(anc.resolve()))
        for anc in [cur, *cur.parents]:
            immutable_ancestors.add(str(anc))

        safe_sym_res = extract_openshell_landlock(
            OpenShellPolicyConfig(
                read_only=[str(link_path)],
                include_workdir=False,
                compatibility="hard_requirement",
                path_open_mode="privileged",
                immutable_dirs=immutable_ancestors,
            )
        )
        assert safe_sym_res.landlock is not None
        assert safe_sym_res.landlock.enforced is True
        assert safe_sym_res.landlock.rules[0].resolved_path == str(target_dir.resolve())
        assert len(safe_sym_res.landlock.rules[0].followed_symlinks) >= 1

    def test_capability_free_baseline_omits_private_root_and_symlinks(
        self, tmp_path: Path
    ) -> None:
        for name in ("bin", "etc", "sandbox", ".openshell"):
            (tmp_path / name).mkdir()
        (tmp_path / "root-alias").symlink_to(tmp_path)

        res = extract_openshell_baseline(tmp_path)
        assert res.landlock is not None
        assert res.landlock.enforced is True
        allowed_names = [Path(r.resolved_path).name for r in res.landlock.rules]
        assert allowed_names == ["bin", "etc", "sandbox"]

        # Reject symlinked `.openshell`
        bad_root = tmp_path / "bad_root"
        bad_root.mkdir()
        pub = bad_root / "public"
        pub.mkdir()
        (bad_root / ".openshell").symlink_to(pub)
        bad_ll = compile_capability_free_baseline(bad_root)
        assert bad_ll.enforced is False
        assert bad_ll.fatal_error is not None


# ---------------------------------------------------------------------------
# 7. Round-Trip JSON Serialization Tests for ALL AST Types
# ---------------------------------------------------------------------------


class TestASTRoundTripJSON:
    def test_roundtrip_all_ast_types_via_json(self) -> None:
        prov = SourceProvenance(
            file="src/example.rs",
            start_line=10,
            end_line=25,
            symbol="compile",
            note="exact span",
        )
        sbpl = ParsedSBPLProfile(
            version=1,
            imports=["system.sb"],
            default_action="deny",
            params={"ROOT": "/ws"},
            rules=[
                SBPLRule(
                    action="deny",
                    operations=["default"],
                    modifiers=[SBPLModifier(kind="message", value="TAG", raw='(with message "TAG")')],
                    order=0,
                    line=2,
                    raw='(deny default (with message "TAG"))',
                ),
                SBPLRule(
                    action="allow",
                    operations=["file-read*", "file-write*"],
                    filters=[
                        SBPLFilter(
                            kind="require-all",
                            children=[
                                SBPLFilter(
                                    kind="subpath",
                                    value="/ws",
                                    param_name="ROOT",
                                    raw='(subpath (param "ROOT"))',
                                ),
                                SBPLFilter(
                                    kind="regex",
                                    value=r"^/ws/.*\.py$",
                                    is_regex_literal=True,
                                    raw=r'(regex #"^/ws/.*\.py$")',
                                ),
                            ],
                            raw="(require-all ...)",
                        )
                    ],
                    condition="(defined? 'TIOCSTI)",
                    order=1,
                    line=3,
                    raw="(allow ...)",
                ),
            ],
            extra_forms=["(debug deny)"],
            raw_profile="(version 1)\n(deny default)\n",
        )
        bwrap = ParsedBwrapProfile(
            binary="bwrap",
            mounts=[
                BwrapMountOp(op="--ro-bind", src="/", dest="/", order=0),
                BwrapMountOp(op="--tmpfs", dest="/tmp", perms="0755", size=4096, order=1),
                BwrapMountOp(op="--remount-ro", dest="/tmp", order=2),
            ],
            flags=BwrapFlags(
                unshare_all=True,
                die_with_parent=True,
                new_session=True,
                chdir="/ws",
                uid=1000,
                gid=1000,
                seccomp_fds=["5"],
                cap_drop=["ALL"],
                setenv=[("K", "V")],
                unsetenv=["SECRET"],
                extra_flags=[("--info-fd", ["6"])],
            ),
            command=["/bin/sh", "-c", "true"],
            raw_argv=["bwrap", "--unshare-all", "--ro-bind", "/", "/"],
        )
        landlock = ExtractedLandlockProfile(
            abi_version=3,
            compatibility="best_effort",
            path_open_mode="privileged",
            handled_access_fs=int(AccessFs.from_all(3)),
            handled_access_flags=AccessFs.from_all(3).flag_names(),
            rules=[
                LandlockRule(
                    configured_path="/ws",
                    resolved_path="/ws",
                    access_mask=int(AccessFs.from_all(3)),
                    access_flags=AccessFs.from_all(3).flag_names(),
                    mode="read_write",
                    target_kind="directory",
                    followed_symlinks=[],
                    order=0,
                )
            ],
            skipped_paths=[
                LandlockSkippedPath(
                    configured_path="/missing",
                    mode="read_only",
                    reason="not_found",
                    fatal=False,
                    detail="path does not exist",
                )
            ],
            enforced=True,
            include_workdir=True,
            workdir="/ws",
        )

        # Verify each standalone AST type round-trips cleanly through JSON
        assert SourceProvenance.from_dict(json.loads(json.dumps(prov.to_dict()))) == prov
        assert ParsedSBPLProfile.from_dict(json.loads(json.dumps(sbpl.to_dict()))) == sbpl
        assert ParsedBwrapProfile.from_dict(json.loads(json.dumps(bwrap.to_dict()))) == bwrap
        assert (
            ExtractedLandlockProfile.from_dict(json.loads(json.dumps(landlock.to_dict())))
            == landlock
        )

        # Verify TargetExtractionResult JSON round-trip for all 3 backends
        for backend, raw_art, kw in [
            ("sbpl", sbpl.raw_profile, {"sbpl": sbpl}),
            ("bwrap", bwrap.raw_argv, {"bwrap": bwrap}),
            ("landlock", "{}", {"landlock": landlock}),
        ]:
            res = TargetExtractionResult(
                target="test-target",
                commit_sha="0123456789abcdef",
                backend=backend,
                extraction_method="unit-test",
                raw_artifact=raw_art,
                provenance=[prov],
                metadata={"k": [1, 2, 3]},
                **kw,
            )
            encoded = res.to_json()
            decoded = TargetExtractionResult.from_json(encoded)
            assert decoded == res
