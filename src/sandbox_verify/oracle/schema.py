"""JSON records for POSIX fixtures, observations, and offline backend descriptions."""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from typing import Any, Literal, Self, get_args

EntryKind = Literal["dir", "file", "symlink"]
Operation = Literal[
    "open_read", "open_write", "create_file", "mkdir", "unlink", "rename",
    "symlink", "link", "stat", "fcntl",
]
Backend = Literal["sbpl", "bwrap", "landlock", "unconfined"]
OracleMode = Literal["dry_run", "unconfined_check", "live"]
KERNEL_PLATFORMS = {"sbpl": "Darwin", "bwrap": "Linux", "landlock": "Linux"}
Snapshot = dict[str, dict[str, Any]]


def _json_value(value):
    if isinstance(value, (tuple, list)):
        return [_json_value(item) for item in value]
    if isinstance(value, dict):
        return {key: _json_value(item) for key, item in value.items()}
    return value


def _sequence(value, name):
    if not isinstance(value, (list, tuple)):
        raise ValueError(f"{name} must be an array")
    return value


def _strings(*values):
    if any(not isinstance(value, str) for value in values):
        raise ValueError("expected string fields")


class _Record:
    def to_dict(self) -> dict[str, Any]:
        return _json_value(asdict(self))

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Self:
        if not isinstance(data, dict):
            raise ValueError(f"{cls.__name__} must be a JSON object")
        return cls(**data)


@dataclass(frozen=True)
class InitialEntry(_Record):
    path: str
    kind: EntryKind
    content: str = ""
    target: str = ""
    mode: int | None = None

    def __post_init__(self):
        _strings(self.path, self.content, self.target)
        if self.kind not in get_args(EntryKind) or not self.path:
            raise ValueError("an initial entry requires a path and a valid kind")
        if self.kind == "symlink" and (not self.target or self.mode is not None):
            raise ValueError("a symbolic link requires a target and no mode")
        if self.mode is not None and (type(self.mode) is not int or not 0 <= self.mode <= 0o777):
            raise ValueError("mode must contain only POSIX permission bits")


@dataclass(frozen=True)
class TraceStep(_Record):
    op: Operation
    path: str = ""
    dest: str = ""
    content: str = ""
    target: str = ""
    cmd: int = 0

    def __post_init__(self):
        _strings(self.path, self.dest, self.content, self.target)
        if type(self.cmd) is not int or self.cmd < 0:
            raise ValueError("cmd must be a non-negative integer")
        if self.op not in get_args(Operation):
            raise ValueError(f"unknown operation {self.op!r}")
        if not self.path:
            raise ValueError(f"{self.op} requires a path")
        if self.op in ("link", "rename") and not self.dest:
            raise ValueError(f"{self.op} requires a destination")
        if self.op == "symlink" and not self.target:
            raise ValueError("symlink requires a target")
        if self.op == "fcntl" and self.cmd <= 0:
            raise ValueError("fcntl requires a positive command number")


@dataclass(frozen=True)
class BackendExecSpec(_Record):
    """Backend inputs are data only. Local replay ignores environment overrides."""

    backend: Backend
    sbpl_profile: str | None = None
    bwrap_argv: list[str] | None = None
    landlock_config: dict[str, Any] | None = None
    extra_env: dict[str, str] | None = None

    def __post_init__(self):
        if self.backend not in get_args(Backend):
            raise ValueError(f"unknown backend {self.backend!r}")
        if self.sbpl_profile is not None:
            _strings(self.sbpl_profile)
        if self.bwrap_argv is not None:
            args = _sequence(self.bwrap_argv, "bwrap_argv")
            _strings(*args)
            object.__setattr__(self, "bwrap_argv", list(args))
        if self.landlock_config is not None and not isinstance(self.landlock_config, dict):
            raise ValueError("landlock_config must be an object")
        if self.extra_env is not None:
            if not isinstance(self.extra_env, dict):
                raise ValueError("extra_env must be an object")
            _strings(*self.extra_env, *self.extra_env.values())


@dataclass(frozen=True)
class OracleCase(_Record):
    """Relative paths start at the fixture root. Link targets retain POSIX semantics."""

    case_id: str
    description: str
    workspace_rel: str = "ws"
    aux_roots: tuple[str, ...] = ("tmp",)
    initial_entries: tuple[InitialEntry, ...] = ()
    steps: tuple[TraceStep, ...] = ()
    backend_spec: BackendExecSpec = field(default_factory=lambda: BackendExecSpec("unconfined"))
    expected_property: str = "P1"
    check_paths: tuple[str, ...] = ()

    def __post_init__(self):
        _strings(self.case_id, self.description, self.workspace_rel, self.expected_property)
        if not self.case_id:
            raise ValueError("case_id must be nonempty")
        for name in ("aux_roots", "check_paths"):
            values = tuple(_sequence(getattr(self, name), name))
            _strings(*values)
            object.__setattr__(self, name, values)
        for name, record in (("initial_entries", InitialEntry), ("steps", TraceStep)):
            items = _sequence(getattr(self, name), name)
            values = tuple(x if isinstance(x, record) else record.from_dict(x) for x in items)
            object.__setattr__(self, name, values)
        if not isinstance(self.backend_spec, BackendExecSpec):
            spec = BackendExecSpec.from_dict(self.backend_spec)
            object.__setattr__(self, "backend_spec", spec)


@dataclass(frozen=True)
class StepOutcome(_Record):
    index: int
    op: Operation
    ok: bool
    errno_name: str | None = None
    error: str | None = None
    read_preview: str | None = None
    detail: dict[str, Any] | None = None


@dataclass(frozen=True)
class OracleResult(_Record):
    """Describe an observation, including unsuccessful attempts and previews."""

    case_id: str
    backend: Backend
    mode: OracleMode
    platform_sys: str
    command_argv: list[str]
    exit_code: int | None
    step_outcomes: list[StepOutcome]
    before_snapshot: Snapshot
    after_snapshot: Snapshot
    stdout: str
    stderr: str
    duration_ms: float
    fixture_root: str | None = None
    rendered_spec: BackendExecSpec | None = None

    def __post_init__(self):
        _strings(self.case_id, self.mode, self.backend, self.platform_sys, self.stderr)
        if self.mode not in get_args(OracleMode):
            raise ValueError(f"unknown oracle mode {self.mode!r}")
        if self.backend not in get_args(Backend):
            raise ValueError(f"unknown backend {self.backend!r}")
        if self.exit_code is not None and type(self.exit_code) is not int:
            raise ValueError("exit_code must be an integer or null")
        argv = list(_sequence(self.command_argv, "command_argv"))
        _strings(*argv)
        object.__setattr__(self, "command_argv", argv)
        outcomes = [x if isinstance(x, StepOutcome) else StepOutcome.from_dict(x)
                    for x in _sequence(self.step_outcomes, "step_outcomes")]
        object.__setattr__(self, "step_outcomes", outcomes)
        if self.rendered_spec is not None and not isinstance(self.rendered_spec, BackendExecSpec):
            spec = BackendExecSpec.from_dict(self.rendered_spec)
            object.__setattr__(self, "rendered_spec", spec)
        if self.rendered_spec is not None and self.rendered_spec.backend != self.backend:
            raise ValueError("rendered_spec backend differs from result backend")

        if self.mode == "dry_run":
            if self.exit_code is not None or outcomes:
                raise ValueError("dry_run cannot contain an exit code or step outcomes")
        elif self.mode == "unconfined_check":
            if self.backend != "unconfined":
                raise ValueError("unconfined_check requires the unconfined backend")
        elif self.backend == "unconfined":
            # The live harness still returns this pair for its direct Python
            # replay. Keep that in-memory API only, never its old wire label.
            if (self.exit_code is None or self.rendered_spec is not None
                    or not self._direct_replay()):
                raise ValueError("live requires a confined backend")
        elif self._direct_replay():
            raise ValueError("direct local replay cannot claim a confined backend")
        elif self.exit_code is None:
            required = KERNEL_PLATFORMS[self.backend]
            diagnostic = (f"platform_unsupported: backend {self.backend!r} requires "
                          f"{required}, got {self.platform_sys}")
            if self.platform_sys == required or self.stderr != diagnostic or outcomes:
                raise ValueError("live requires an exit code unless the platform is unsupported")

    def _direct_replay(self) -> bool:
        argv = self.command_argv
        return (len(argv) == 4 and argv[1:3] == ["-I", "-S"]
                and argv[3].endswith("/replay.py"))

    def to_dict(self) -> dict[str, Any]:
        data = super().to_dict()
        if self.mode == "live" and self.backend == "unconfined":
            data["mode"] = "unconfined_check"
        return data

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Self:
        if (isinstance(data, dict) and data.get("mode") == "live"
                and data.get("backend") == "unconfined"):
            raise ValueError("live requires a confined backend")
        try:
            return super().from_dict(data)
        except TypeError as exc:
            raise ValueError("invalid oracle result fields") from exc

    def _landlock_omitted(self) -> bool:
        if self.rendered_spec is not None:
            plan = self.rendered_spec.landlock_config or {}
            if plan.get("ruleset_omitted"):
                return True
        # landlock_exec emits enforcement metadata separately from step JSON.
        for line in self.stderr.splitlines():
            if '"enforcement"' not in line:
                continue
            try:
                diagnostic = json.loads(line)
            except json.JSONDecodeError:
                return True
            if not isinstance(diagnostic, dict):
                return True
            enforcement = diagnostic.get("enforcement")
            if (not isinstance(enforcement, dict) or enforcement.get("applied") is not True
                    or enforcement.get("ruleset_omitted")):
                return True
        return False

    def enforcement_state(self) -> str:
        if self.backend == "unconfined":
            return "unconfined"
        if self.backend == "landlock" and self._landlock_omitted():
            return "omitted_fail_open"
        return "enforced"

    def is_certified_live_observation(self, *, allow_omitted_ruleset: bool = False) -> bool:
        """Check trace integrity. Receipt construction also checks both snapshots."""
        if (self.mode != "live" or self.backend not in KERNEL_PLATFORMS
                or self.platform_sys != KERNEL_PLATFORMS[self.backend]
                or self.exit_code != 0 or not self.step_outcomes or self._direct_replay()
                or self.stderr.startswith("platform_unsupported:")):
            return False
        if self.enforcement_state() == "omitted_fail_open" and allow_omitted_ruleset is not True:
            return False
        for index, step in enumerate(self.step_outcomes):
            if (not isinstance(step, StepOutcome) or type(step.index) is not int
                    or step.index != index or step.op not in get_args(Operation)):
                return False
            if step.ok is True:
                if step.errno_name is not None or step.error is not None:
                    return False
            elif (step.ok is not False or not isinstance(step.errno_name, str)
                  or not step.errno_name.strip()):
                return False
        return True

    def is_certified_live_kernel(self) -> bool:
        """Require a successful, ordered trace. Process success alone is insufficient."""
        return self.is_certified_live_observation() and all(
            step.ok is True for step in self.step_outcomes
        )
