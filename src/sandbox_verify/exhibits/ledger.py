"""Read saved reports without replaying a trace or starting a solver.

The live report stores observations, not the original OracleCase objects. The
case digest therefore covers the observed input (identity, pre-state and
ordered operation names). The program digest covers the rendered backend
specification, or the recorded command when no specification was saved.
Positive receipts attest to all steps succeeding under enforcement. Observation
receipts also cover labelled denials and explicitly documented omissions.
Separate byte digests identify the complete, unmodified source reports.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import asdict, dataclass, fields
from pathlib import Path
from typing import Any, get_args

from sandbox_verify.artifact.release_digest import SourceTreeDigest
from sandbox_verify.eval.complexity import Distribution
from sandbox_verify.eval.parser_bench import (
    KernelEvidenceRecord,
    observation_evidence_from_oracle_result,
    validate_kernel_evidence,
)
from sandbox_verify.oracle.schema import KERNEL_PLATFORMS, Operation, OracleResult
from sandbox_verify.scale import S1Row, S2Row, S3Row

# Printed in place of a short digest when no source tree was pinned, so a paper
# built from an unpinned bundle says so instead of omitting the claim.
UNPINNED = "unpinned"


class _Record:
    def to_dict(self) -> dict:
        return asdict(self)

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), allow_nan=False, indent=2, sort_keys=True) + "\n"


def _digest(value: object) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(data.encode()).hexdigest()


@dataclass(frozen=True)
class CertifiedOracleCaseSummary(_Record):
    source: str
    position: int
    case_id: str
    backend: str
    operations: tuple[str, ...]
    statuses: tuple[str, ...]
    completed: bool
    startup_blocked: bool
    evidence: KernelEvidenceRecord | None
    exclusion: str | None
    observation_receipt: KernelEvidenceRecord | None
    enforcement_state: str

    @property
    def ref(self) -> str:
        return f"{self.source[0].upper()}{self.position:02d}"

    @property
    def positive_receipt(self) -> KernelEvidenceRecord | None:
        """Preserve the original positive-only evidence field and JSON key."""
        return self.evidence

    @property
    def observation_kind(self) -> str | None:
        """Recheck the binding and its correspondence to the displayed outcomes."""
        e = self.observation_receipt
        if e is None:
            if self.positive_receipt is not None:
                raise ValueError("positive receipt has no observation binding")
            return None
        valid, reason = validate_kernel_evidence(e)
        if not valid:
            raise ValueError(reason)
        state = "omitted_fail_open" if e.observation_kind == "omitted_fail_open" else "enforced"
        if (not self.completed or self.startup_blocked or self.exclusion
                or e.case_id != self.case_id or e.backend != self.backend
                or e.platform_sys != {"macos": "Darwin", "linux": "Linux"}[self.source]
                or e.step_count != len(self.statuses) or e.step_count != len(self.operations)
                or "ERR" in self.statuses
                or e.denied_step_count != len(self.statuses) - self.statuses.count("OK")
                or self.enforcement_state != state):
            raise ValueError("kernel evidence does not match the exhibit row")
        if self.positive_receipt != (e if e.observation_kind == "positive_all_ok" else None):
            raise ValueError("positive receipt disagrees with the observation binding")
        return e.observation_kind

    @property
    def certified(self) -> bool:
        return self.observation_kind == "positive_all_ok"


@dataclass(frozen=True)
class StepFlip(_Record):
    index: int
    before: str
    after: str


@dataclass(frozen=True)
class BeforeAfterPairSummary(_Record):
    base_id: str
    before_ref: str
    after_ref: str
    flips: tuple[StepFlip, ...]

    @property
    def flipped(self) -> bool:
        return bool(self.flips)


@dataclass(frozen=True)
class VerificationCase(_Record):
    finding_id: str
    agent: str
    backend: str
    property_checked: str
    d_sel: int
    raw_status: str
    raw_min_k: int
    raw_solve_ms: float
    hardened_status: str
    hardened_non_vacuous_sat: bool
    smt_verify_cross_check_status: str


@dataclass(frozen=True)
class HardeningSummary(_Record):
    backend: str
    policies: int
    overhead: Distribution | None
    isolated: tuple[int, int]
    shared_ancestor: tuple[int, int]
    protected_before: int
    protected_after: int
    protected_total: int


@dataclass(frozen=True)
class ExhibitBundleData(_Record):
    input_sha256: dict[str, str]
    oracle: tuple[CertifiedOracleCaseSummary, ...]
    pairs: tuple[BeforeAfterPairSummary, ...]
    e2e: tuple[VerificationCase, ...]
    s1: tuple[S1Row, ...]
    s2: tuple[S2Row, ...]
    s3: tuple[S3Row, ...]
    hardening: tuple[HardeningSummary, ...]
    supplied_linux_release: str | None = None
    # The entry-free content-addressed identity of the released sources, or
    # nothing when the caller pinned no source tree.
    source_tree_digest: dict[str, Any] | None = None

    @property
    def source_tree_sha256(self) -> str | None:
        return (self.source_tree_digest or {}).get("aggregate_sha256")

    @property
    def source_tree_short(self) -> str:
        return (self.source_tree_digest or {}).get("short_digest") or UNPINNED

    @property
    def source_tree_file_count(self) -> int | None:
        return (self.source_tree_digest or {}).get("file_count")

    @property
    def source_tree_environment(self) -> dict[str, str | None] | None:
        return (self.source_tree_digest or {}).get("environment")

    @property
    def certified_count(self) -> int:
        """Legacy count of positive receipts."""
        return self.certified_positive_count

    @property
    def certified_observation_count(self) -> int:
        return sum(c.observation_kind is not None for c in self.oracle)

    @property
    def certified_positive_count(self) -> int:
        return sum(c.certified for c in self.oracle)

    @property
    def certified_denial_count(self) -> int:
        return sum(c.observation_kind == "kernel_denial_observed" for c in self.oracle)

    @property
    def certified_omitted_fail_open_count(self) -> int:
        return sum(c.observation_kind == "omitted_fail_open" for c in self.oracle)

    @property
    def certified_by_platform(self) -> dict[str, int]:
        return {
            source: sum(c.observation_kind is not None for c in self.oracle if c.source == source)
            for source in ("macos", "linux")
        }

    @property
    def startup_blocked_count(self) -> int:
        return sum(c.startup_blocked for c in self.oracle)

    @property
    def completed_count(self) -> int:
        return sum(c.completed for c in self.oracle)

    @property
    def flipped_count(self) -> int:
        return sum(p.flipped for p in self.pairs)

    @property
    def step_flip_count(self) -> int:
        return sum(len(p.flips) for p in self.pairs)


@dataclass(frozen=True)
class ExhibitManifest(_Record):
    """Output hashes cover every payload except the manifest itself.

    The legacy certified_live and evidence_bindings fields count positive traces.
    Observation bindings cover all certified cases. Exclusions refer to observations.
    The source tree fields bind the exhibits to the content of the released
    sources without relying on any revision history, and are unpinned when the
    caller supplied no source tree.
    """

    input_sha256: dict[str, str]
    output_sha256: dict[str, str]
    hygiene_passed: bool
    expected_live: int
    completed_live: int
    certified_live: int
    evidence_bindings: dict[str, str]
    certified_observation_count: int
    certified_positive_count: int
    certified_denial_count: int
    certified_omitted_fail_open_count: int
    certified_by_platform: dict[str, int]
    observation_bindings: dict[str, str]
    exclusions: dict[str, str]
    startup_blocked: int
    pairs_flipped: int
    step_transitions: int
    supplied_linux_release: str | None
    source_tree_sha256: str | None = None
    source_tree_short: str | None = None
    source_tree_file_count: int | None = None
    environment: dict[str, str | None] | None = None


def _rows(report: dict, key: str) -> list[dict]:
    rows = report[key]
    if not isinstance(rows, list) or not rows or not all(isinstance(r, dict) for r in rows):
        raise ValueError(f"expected a nonempty {key} array")
    return rows


def _documented_omission(result: OracleResult) -> bool:
    """Opt in only for an explicit plan, with matching diagnostics when present."""
    if result.backend != "landlock" or result.rendered_spec is None:
        return False
    plan = result.rendered_spec.landlock_config or {}
    if plan.get("ruleset_omitted") is not True:
        return False
    for line in result.stderr.splitlines():
        if '"enforcement"' not in line:
            continue
        diagnostic = json.loads(line, object_pairs_hook=_unique_keys)
        enforcement = diagnostic.get("enforcement") if isinstance(diagnostic, dict) else None
        if (not isinstance(enforcement, dict) or enforcement.get("ruleset_omitted") is not True
                or enforcement.get("applied") is not False):
            return False
    return True


def _oracle_case(source: str, position: int, raw: dict) -> CertifiedOracleCaseSummary:
    r = OracleResult.from_dict(raw)
    kernel = "Darwin" if source == "macos" else "Linux"
    supported = (r.mode == "live" and r.platform_sys == KERNEL_PLATFORMS.get(r.backend) == kernel
                 and not r.stderr.startswith("platform_unsupported:"))
    ops = tuple(step.op for step in r.step_outcomes)
    statuses = []
    ordered = True
    for i, step in enumerate(r.step_outcomes):
        if (type(step.index) is not int or step.index != i or step.op not in get_args(Operation)
                or type(step.ok) is not bool
                or (step.ok and (step.errno_name is not None or step.error is not None))):
            ordered = False
        if step.errno_name is not None and not re.fullmatch(r"E[A-Z0-9]+", step.errno_name):
            raise ValueError("invalid errno label")
        statuses.append("OK" if step.ok is True else step.errno_name or "ERR")

    completed = supported and r.exit_code == 0 and bool(ops) and ordered
    startup = (supported and r.exit_code not in (None, 0) and not ops
               and not (r.exit_code == 124 and "timed out" in r.stderr.lower()))
    observation = None
    positive = r.is_certified_live_kernel()
    state = r.enforcement_state()
    if not supported:
        exclusion = "non_live_or_unsupported"
    elif not completed:
        exclusion = "startup_blocked" if startup else "incomplete_trace"
    elif "ERR" in statuses:
        exclusion = "step_error"
    elif state == "omitted_fail_open" and not _documented_omission(r):
        exclusion = "unverified_omission"
    elif not (r.rendered_spec or r.command_argv):
        exclusion = "missing_program"
    else:
        observed = {"case_id": r.case_id, "backend": r.backend, "platform": r.platform_sys,
                    "operations": ops, "before_snapshot": r.before_snapshot}
        program = r.rendered_spec.to_dict() if r.rendered_spec else r.command_argv
        try:
            receipt = observation_evidence_from_oracle_result(
                r, case_sha256=_digest(observed), program_sha256=_digest(program),
                expected_property=("All recorded steps succeed" if positive
                                   else "Ordered live step outcomes with complete snapshots"),
                allow_omitted_ruleset=state == "omitted_fail_open",
            )
        except ValueError:
            # A process can complete without usable snapshot evidence.
            receipt = None
        if receipt is not None and validate_kernel_evidence(receipt)[0]:
            observation = receipt
        exclusion = None if observation else "unverified_evidence"
    return CertifiedOracleCaseSummary(
        source, position, r.case_id, r.backend, ops, tuple(statuses), completed, startup,
        evidence=observation if positive else None, exclusion=exclusion,
        observation_receipt=observation, enforcement_state=state,
    )


def _oracle(report: dict, source: str) -> tuple[CertifiedOracleCaseSummary, ...]:
    rows = _rows(report, "results")
    cases = tuple(_oracle_case(source, i, row) for i, row in enumerate(rows, 1))
    if report.get("mode", "live") != "live" and any(c.completed for c in cases):
        raise ValueError("live trace in a non-live report")
    if report.get("summary", {}).get("total", len(rows)) != len(rows):
        raise ValueError("oracle case count disagrees with report")
    if len({c.case_id for c in cases}) != len(cases) or any(not c.case_id.strip() for c in cases):
        raise ValueError("duplicate or empty oracle case ID")
    return cases


def _pairs(cases: tuple[CertifiedOracleCaseSummary, ...]) -> tuple[BeforeAfterPairSummary, ...]:
    by_id = {(c.source, c.case_id): c for c in cases if c.completed}
    pairs = []
    for before in by_id.values():
        if not before.case_id.endswith("_before"):
            continue
        base = before.case_id.removesuffix("_before")
        after = by_id.get((before.source, base + "_after"))
        if after is None:
            continue
        if before.backend != after.backend or before.operations != after.operations:
            raise ValueError("before and after traces are not comparable")
        flips = tuple(StepFlip(i, a, b) for i, (a, b) in
                      enumerate(zip(before.statuses, after.statuses, strict=True)) if a != b)
        pairs.append(BeforeAfterPairSummary(base, before.ref, after.ref, flips))
    return tuple(pairs)


def _count(value: int) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative integer")
    return value


def _number(value: float) -> float:
    if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
        raise ValueError("expected a finite nonnegative measurement")
    return value


def _verification(report: dict) -> tuple[VerificationCase, ...]:
    rows = _rows(report, "cases")
    columns = fields(VerificationCase)
    cases = tuple(VerificationCase(**{f.name: r[f.name] for f in columns}) for r in rows)
    if len({c.finding_id for c in cases}) != len(rows):
        raise ValueError("duplicate verification ID")
    for c in cases:
        _count(c.d_sel)
        _count(c.raw_min_k)
        _number(c.raw_solve_ms)
        if (type(c.hardened_non_vacuous_sat) is not bool
                or c.raw_status not in ("sat", "unsat", "unknown")
                or c.hardened_status not in ("sat", "unsat", "unknown")
                or any(b not in KERNEL_PLATFORMS for b in c.backend.split("/"))
                or not re.fullmatch(r"[A-Za-z0-9_&%#.$+~-]+", c.finding_id)
                or not re.fullmatch(r"[a-zA-Z0-9_-]+", c.agent)
                or not re.fullmatch(r"P\d+(?:\+P\d+)*", c.property_checked)
                or not re.fullmatch(r"[A-Z_-]+", c.smt_verify_cross_check_status)):
            raise ValueError("invalid verification table field")
    summary = report.get("summary", {})
    controls = {c.finding_id for c in cases if c.raw_status == "unsat"}
    if (summary.get("total_cases", len(cases)) != len(cases)
            or set(summary.get("negative_control_ids", controls)) != controls):
        raise ValueError("inconsistent verification summary")
    return cases


def _hardening(report: dict) -> tuple[HardeningSummary, ...]:
    rows = _rows(report, "rows")
    backends = ("sbpl", "bwrap", "landlock")
    policies = {(r["benchmark_id"], r["scenario"]) for r in rows}
    if len({key for key, _ in policies}) != len(policies):
        raise ValueError("inconsistent scenario for a paired policy")
    if any(r["backend"] not in backends for r in rows):
        raise ValueError("unknown hardening backend")
    summaries = []
    for backend in backends:
        group = [r for r in rows if r["backend"] == backend]
        if (len(group) != len(policies)
                or {(r["benchmark_id"], r["scenario"]) for r in group} != policies):
            raise ValueError("unpaired hardening policies")
        rates = []
        losses = {"isolated": [0, 0], "shared_ancestor": [0, 0]}
        before = after = total = 0
        for r in group:
            n, m = _count(r["rule_count_before"]), _count(r["rule_count_after"])
            if n:
                rates.append((m - n) / n)
            eligible = _count(r["benign_ops_allowed_before"])
            rate = _number(r["false_block_rate"])
            lost = eligible * rate
            if rate > 1 or not math.isclose(lost, round(lost)):
                raise ValueError("inconsistent false block count")
            group_loss = losses[r["scenario"]]
            group_loss[0] += round(lost)
            group_loss[1] += eligible
            p = _count(r["protected_ops_total"])
            b = _count(r["protected_ops_blocked_before"])
            a = _count(r["protected_ops_blocked_after"])
            if max(a, b) > p:
                raise ValueError("invalid protected block count")
            before += b
            after += a
            total += p
        summaries.append(HardeningSummary(
            backend, len(group), Distribution.of(rates) if rates else None,
            tuple(losses["isolated"]), tuple(losses["shared_ancestor"]), before, after, total,
        ))
    return tuple(summaries)


def _scale(report: dict) -> tuple[tuple[S1Row, ...], tuple[S2Row, ...], tuple[S3Row, ...]]:
    s1 = tuple(S1Row.from_dict(r) for r in _rows(report, "s1"))
    s2 = tuple(S2Row.from_dict(r) for r in _rows(report, "s2"))
    s3 = tuple(S3Row.from_dict(r) for r in _rows(report, "s3"))
    for r in (*s1, *s2, *s3):
        if r.backend not in KERNEL_PLATFORMS or r.status not in ("sat", "unsat"):
            raise ValueError("invalid scalability backend or result")
        _count(r.k)
        _number(r.solve_ms)
        if isinstance(r, S2Row):
            _count(r.rules)
            _number(r.bmc_ms)
            _number(r.dfa_ms)
            _number(r.harden_ms)
            continue
        if isinstance(r, S1Row):
            baseline, fast, status = _number(r.plain_ms), r.solve_ms, r.plain_status
        else:
            _count(r.depth)
            _count(r.contracted_depth)
            baseline, fast, status = r.solve_ms, _number(r.contracted_ms), r.contracted_status
        if (r.profile not in ("raw", "hardened") or status != r.status or not fast
                or not math.isclose(_number(r.speedup), baseline / fast)):
            raise ValueError("inconsistent solver comparison")
    return s1, s2, s3


def source_tree_binding(value: object) -> dict[str, Any]:
    """Normalize a published source-tree binding, or reject it.

    The binding reaches a paper macro and a manifest, so it is revalidated and
    rebuilt here rather than copied through. Entries are dropped: an exhibit
    names the aggregate identity, not the file list behind it.
    """
    if not isinstance(value, dict):
        raise ValueError("expected a source tree digest object")
    try:
        return SourceTreeDigest.from_dict(value).summary()
    except (KeyError, TypeError) as exc:
        raise ValueError("incomplete source tree digest") from exc


def _unique_keys(pairs: list[tuple[str, object]]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON field")
    return result


def load_bundle(macos_live: Path, linux_live: Path, e2e_report: Path,
                scale_report: Path, hardening_study: Path, *,
                linux_release: str | None = None,
                source_tree_digest: dict[str, Any] | None = None) -> ExhibitBundleData:
    if linux_release is not None and not re.fullmatch(r"[0-9]+(?:\.[0-9]+){1,2}", linux_release):
        raise ValueError("expected a numeric Linux release")
    binding = None if source_tree_digest is None else source_tree_binding(source_tree_digest)
    digests = {}

    def read(name: str, path: Path) -> dict:
        raw = Path(path).read_bytes()
        digests[name] = hashlib.sha256(raw).hexdigest()
        report = json.loads(raw, object_pairs_hook=_unique_keys)
        if not isinstance(report, dict):
            raise ValueError("expected a JSON report object")
        return report

    cases = (_oracle(read("macos_live", macos_live), "macos")
             + _oracle(read("linux_live", linux_live), "linux"))
    e2e = _verification(read("e2e_report", e2e_report))
    s1, s2, s3 = _scale(read("scale_report", scale_report))
    hardening = _hardening(read("hardening_study", hardening_study))
    return ExhibitBundleData(digests, cases, _pairs(cases), e2e, s1, s2, s3,
                             hardening, linux_release, binding)
