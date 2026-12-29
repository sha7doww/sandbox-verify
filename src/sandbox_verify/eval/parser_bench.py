"""In-memory parser and AST benchmarks. No backend is executed."""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Callable, Iterator
from dataclasses import asdict, dataclass, replace
from functools import partial
from unicodedata import normalize

from sandbox_verify.extractors.ast_types import (
    AccessFs,
    ExtractedLandlockProfile,
    LandlockRule,
    LandlockSkippedPath,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
)
from sandbox_verify.extractors.bwrap_parser import parse_bwrap_argv
from sandbox_verify.extractors.sbpl_parser import parse_sbpl
from sandbox_verify.oracle.schema import KERNEL_PLATFORMS, OracleResult, Snapshot

from . import _measure

Profile = ParsedSBPLProfile | ParsedBwrapProfile | ExtractedLandlockProfile
SCALES = (("small", 10), ("medium", 50), ("large", 200))


@dataclass(frozen=True)
class ParserBenchmarkRow:
    backend: str
    scale: str
    rule_count: int
    ast_nodes: int
    parse_ms: float
    round_trip_ms: float
    parse_success: bool
    round_trip_verified: bool

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class VerificationMetricRow:
    benchmark_id: str
    backend: str
    verdict: str
    latency_ms: float


@dataclass(frozen=True)
class HardeningMetricRow:
    benchmark_id: str
    backend: str
    rules_changed: int
    latency_ms: float


@dataclass(frozen=True)
class KernelEvidenceRecord:
    """A compact receipt for a trace. The producer retains the original inputs.

    The witness digest covers the oracle record, including steps, backend
    diagnostics and both snapshots. The binding detects changes to the receipt.
    Neither hash authenticates the producer.
    """

    case_id: str
    backend: str
    mode: str
    platform_sys: str
    case_sha256: str
    program_sha256: str
    exit_code: int
    step_count: int
    expected_property: str
    snapshot_verified: bool
    witness_sha256: str = ""
    binding_sha256: str = ""
    observation_kind: str = "positive_all_ok"
    denied_step_count: int = 0

    def to_dict(self) -> dict:
        return asdict(self)

    def binding_digest(self) -> str:
        fields = self.to_dict()
        del fields["binding_sha256"]
        # The original receipt format implicitly encoded exactly this pair.
        # Any deviation binds both fields, including a zero count for an omission.
        if (self.observation_kind == "positive_all_ok"
                and type(self.denied_step_count) is int and self.denied_step_count == 0):
            del fields["observation_kind"], fields["denied_step_count"]
        return _json_digest(fields)


def _json_digest(data: dict) -> str:
    encoded = json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def _is_digest(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-fA-F]{64}", value) is not None


def validate_kernel_evidence(evidence: KernelEvidenceRecord) -> tuple[bool, str]:
    """Check the receipt independently at each boundary, including after JSON import."""
    if not isinstance(evidence, KernelEvidenceRecord):
        return False, "a typed kernel evidence record is required"
    if evidence.mode != "live":
        return False, "evidence must be live"
    if not isinstance(evidence.backend, str) or evidence.backend not in KERNEL_PLATFORMS:
        return False, "invalid kernel backend"
    if evidence.platform_sys != KERNEL_PLATFORMS[evidence.backend]:
        return False, "platform does not match backend"
    if type(evidence.exit_code) is not int or evidence.exit_code != 0:
        return False, "kernel execution must exit successfully"
    if type(evidence.step_count) is not int or evidence.step_count < 1:
        return False, "kernel execution requires at least one step"
    denied = evidence.denied_step_count
    if type(denied) is not int or not 0 <= denied <= evidence.step_count:
        return False, "invalid denied_step_count"
    if evidence.observation_kind == "positive_all_ok":
        if denied:
            return False, "positive evidence cannot contain denied steps"
    elif evidence.observation_kind == "kernel_denial_observed":
        if not denied:
            return False, "denial evidence requires a denied step"
    elif evidence.observation_kind == "omitted_fail_open":
        if evidence.backend != "landlock":
            return False, "only Landlock can omit a ruleset"
    else:
        return False, "invalid observation_kind"
    if evidence.snapshot_verified is not True:
        return False, "unverified snapshot"
    for name in ("case_id", "expected_property"):
        value = getattr(evidence, name)
        if not isinstance(value, str) or not value.strip():
            return False, f"missing {name}"
    for name in ("case_sha256", "program_sha256", "witness_sha256", "binding_sha256"):
        if not _is_digest(getattr(evidence, name)):
            return False, f"invalid {name}"
    if evidence.binding_sha256 != evidence.binding_digest():
        return False, "kernel evidence binding mismatch"
    return True, ""


def _complete_snapshot(snapshot: Snapshot) -> bool:
    # A materialized fixture contains at least its workspace directory.
    if not isinstance(snapshot, dict) or not snapshot:
        return False
    for entry in snapshot.values():
        if not isinstance(entry, dict) or entry.get("kind") not in ("file", "dir", "symlink"):
            return False
        if entry["kind"] == "file" and not _is_digest(entry.get("sha256")):
            return False
        if entry["kind"] == "symlink" and not entry.get("symlink_target"):
            return False
    return True


def evidence_from_oracle_result(
    result: OracleResult, *, case_sha256: str, program_sha256: str, expected_property: str,
) -> KernelEvidenceRecord:
    """Bind the caller's input digests to an observed, successful confined trace."""
    if (not isinstance(result, OracleResult) or result.exit_code is None
            or not result.is_certified_live_kernel()):
        raise ValueError("kernel evidence requires a successful live trace")
    return _bind_kernel_evidence(result, case_sha256, program_sha256, expected_property)


def observation_evidence_from_oracle_result(
    result: OracleResult, *, case_sha256: str, program_sha256: str, expected_property: str,
    allow_omitted_ruleset: bool = False,
) -> KernelEvidenceRecord:
    """Bind the recorded outcomes, including labelled denials, to the input digests."""
    if not isinstance(result, OracleResult) or not result.is_certified_live_observation(
        allow_omitted_ruleset=allow_omitted_ruleset
    ):
        raise ValueError("observation evidence requires a valid live trace")
    return _bind_kernel_evidence(result, case_sha256, program_sha256, expected_property)


def _bind_kernel_evidence(
    result: OracleResult, case_sha256: str, program_sha256: str, expected_property: str,
) -> KernelEvidenceRecord:
    if not all(map(_complete_snapshot, (result.before_snapshot, result.after_snapshot))):
        raise ValueError("kernel evidence requires complete before and after snapshots")
    denied = sum(step.ok is False for step in result.step_outcomes)
    kind = "kernel_denial_observed" if denied else "positive_all_ok"
    if result.enforcement_state() == "omitted_fail_open":
        kind = "omitted_fail_open"
    record = KernelEvidenceRecord(
        case_id=result.case_id, backend=result.backend, mode=result.mode,
        platform_sys=result.platform_sys, case_sha256=case_sha256, program_sha256=program_sha256,
        exit_code=result.exit_code, step_count=len(result.step_outcomes),
        expected_property=expected_property, snapshot_verified=True,
        witness_sha256=_json_digest(result.to_dict()),
        observation_kind=kind, denied_step_count=denied,
    )
    record = replace(record, binding_sha256=record.binding_digest())
    valid, reason = validate_kernel_evidence(record)
    if not valid:
        raise ValueError(reason)
    return record


@dataclass(frozen=True, init=False)
class OracleMetricRow:
    benchmark_id: str
    backend: str
    outcome: str
    latency_ms: float
    evidence: KernelEvidenceRecord | None = None

    def __init__(
        self, benchmark_id: str, backend: str, outcome: str | None = None,
        latency_ms: float | None = None, evidence: KernelEvidenceRecord | None = None,
        *, status: str | None = None,
    ):
        # Keep the historical positional API and JSON key while accepting status by name.
        if status is not None and outcome is not None:
            raise ValueError("provide only one of outcome and status")
        if latency_ms is None:
            raise ValueError("oracle metric requires latency_ms")
        object.__setattr__(self, "benchmark_id", benchmark_id)
        object.__setattr__(self, "backend", backend)
        object.__setattr__(self, "outcome", outcome if status is None else status)
        object.__setattr__(self, "latency_ms", latency_ms)
        object.__setattr__(self, "evidence", evidence)
        self.__post_init__()

    @property
    def status(self) -> str:
        return self.outcome

    def __post_init__(self):
        validate_oracle_metric(self)


def validate_oracle_metric(row: OracleMetricRow) -> bool:
    """Return whether a row makes a supported confirmation claim, or reject it."""
    if (not isinstance(row, OracleMetricRow) or not isinstance(row.outcome, str)
            or not row.outcome.strip()):
        raise ValueError("expected an oracle row with a nonempty outcome")
    status = re.sub("[^a-z0-9]", "", normalize("NFKC", row.outcome).casefold())
    negative = re.fullmatch(r"(?:live|kernel)?(?:un|not)(?:confirmed|certified|verified)", status)
    confirmed = negative is None and any(
        word in status for word in ("confirm", "certified", "verified")
    )
    if row.evidence is None:
        if confirmed:
            raise ValueError("oracle confirmation requires kernel evidence")
        return False
    valid, reason = validate_kernel_evidence(row.evidence)
    if not valid:
        raise ValueError(reason)
    if row.evidence.case_id != row.benchmark_id or row.evidence.backend != row.backend:
        raise ValueError("kernel evidence does not match the benchmark and backend")
    if confirmed and row.evidence.observation_kind != "positive_all_ok":
        raise ValueError("oracle confirmation requires positive kernel evidence")
    return confirmed


@dataclass(frozen=True)
class ParserFixture:
    backend: str
    scale: str
    expected_count: int
    parse: Callable[[], Profile]


_NESTED = r"""
(version 1)
(deny default)
(allow file-read*
    (require-all (subpath (param "ROOT"))
                 (require-not (regex #"^/work/cache/.*\.tmp$"))))
(allow file-write*
    (require-any (subpath (param "OUTPUT")) (literal "/work/status.json")))
(deny file-write* (literal "/work/out/index.lock") (with no-report))
"""

_OVERLAYS = (
    "--unshare-all", "--chdir", "/work", "--setenv", "BUILD", "/work/out",
    "--ro-bind", "/source", "/work",
    "--bind", "/output", "/work/out",
    "--ro-bind", "/reference", "/work/out/reference",
    "--perms", "0750", "--size", "1048576", "--tmpfs", "/work/cache",
    "--ro-bind", "/snapshot", "/work/cache",
    "--", "build", "check",
)


def _landlock_input(abi: int, count: int | None = None) -> dict:
    """Prepare a synthetic serialized AST for the existing from_dict decoder."""
    handled = AccessFs.from_all(abi)
    profile = ExtractedLandlockProfile(
        abi_version=abi,
        compatibility="best_effort",
        handled_access_fs=int(handled),
        handled_access_flags=handled.flag_names(),
    )
    if count is None:
        paths = [("/work/input", False), ("/scratch", True), ("/work/build.toml", False)]
        profile.skipped_paths.append(LandlockSkippedPath("/work/out", "read_write", "missing"))
    else:
        paths = [(f"/work/module-{i}", i % 2 == 0) for i in range(count)]
    for i, (path, writable) in enumerate(paths):
        rights = handled if writable else AccessFs.from_read(abi)
        is_file = path.endswith(".toml")
        if is_file:
            rights &= AccessFs.from_file(abi)
        profile.rules.append(LandlockRule(
            configured_path=path, resolved_path=path, access_mask=int(rights),
            access_flags=rights.flag_names(), mode="read_write" if writable else "read_only",
            target_kind="file" if is_file else "directory", order=i,
        ))
    return profile.to_dict()


def parser_fixtures() -> Iterator[ParserFixture]:
    """Build inputs before timing. Landlock measures AST decoding only."""
    for scale, count in SCALES:
        rules = [f'(allow file-read* (subpath "/work/module-{i}"))' for i in range(count)]
        text = "\n".join(["(version 1)", *rules])
        yield ParserFixture("sbpl", scale, count, partial(parse_sbpl, text))
    params = {"ROOT": "/work", "OUTPUT": "/work/out"}
    yield ParserFixture("sbpl", "realistic", 4, partial(parse_sbpl, _NESTED, params=params))

    for scale, count in SCALES:
        argv = []
        for i in range(count):
            argv.extend(("--bind" if i % 2 == 0 else "--ro-bind",
                         f"/input/module-{i}", f"/work/module-{i}"))
        yield ParserFixture("bwrap", scale, count, partial(parse_bwrap_argv, argv))
    yield ParserFixture("bwrap", "realistic", 5, partial(parse_bwrap_argv, _OVERLAYS))

    decode = ExtractedLandlockProfile.from_dict
    for scale, count in SCALES:
        yield ParserFixture("landlock", scale, count, partial(decode, _landlock_input(5, count)))
    yield ParserFixture("landlock", "realistic", 3, partial(decode, _landlock_input(3)))


def _node_count(profile: Profile) -> int:
    """Count AST records, including profile, flags, nested filters and skipped paths."""
    if isinstance(profile, ParsedSBPLProfile):
        return 1 + sum(1 + len(r.all_filters()) + len(r.modifiers) for r in profile.rules)
    if isinstance(profile, ParsedBwrapProfile):
        return 2 + len(profile.mounts)  # profile and flags
    return 1 + len(profile.rules) + len(profile.skipped_paths)


def benchmark_parser(fixture: ParserFixture) -> ParserBenchmarkRow:
    """Fail the run on incomplete parsing, reordering or a lossy JSON round trip."""
    profile, parse_ms = _measure(fixture.parse)
    records = profile.mounts if isinstance(profile, ParsedBwrapProfile) else profile.rules
    expected = list(range(fixture.expected_count))
    if [record.order for record in records] != expected:
        raise ValueError(f"{fixture.backend}/{fixture.scale}: unexpected record count or order")

    def round_trip() -> Profile:
        return type(profile).from_dict(json.loads(json.dumps(profile.to_dict())))

    restored, round_trip_ms = _measure(round_trip)
    if restored != profile or restored.to_dict() != profile.to_dict():
        raise ValueError(f"{fixture.backend}/{fixture.scale}: lossy JSON round trip")
    return ParserBenchmarkRow(
        backend=fixture.backend, scale=fixture.scale, rule_count=len(records),
        ast_nodes=_node_count(profile), parse_ms=parse_ms, round_trip_ms=round_trip_ms,
        parse_success=True, round_trip_verified=True,
    )


def run_parser_benchmarks() -> tuple[ParserBenchmarkRow, ...]:
    return tuple(map(benchmark_parser, parser_fixtures()))
