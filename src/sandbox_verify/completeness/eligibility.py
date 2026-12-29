"""Conditional T2 applicability for a policy and a verification contract.

Section 6.3's closure, locality and budget assumptions are declarations about
the harness/compiler. PolicySpec alone cannot establish them. Defaults describe
the existential, depth-budgeted harness. The additional fragment checks are
grouped with their corresponding hypotheses. No solver verdict is implied.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import asdict, dataclass
import re
from typing import Literal, get_args

from ..ir import PolicySpec
from . import residuals as r

Code = Literal["H1", "H2", "H3", "H4", "H5"]
MODELED_OPERATIONS = (
    "open_read", "open_write", "create_file", "mkdir", "unlink",
    "rename", "symlink", "link", "fcntl_op",
)
_BACKREFERENCE_RE = re.compile(
    r"\([^)]*\).*\\[1-9]|\(\?P=|\\g<[^>]+>|\\k(?:<[^>]+>|'[^']+'|\{[^}]+\})",
    re.DOTALL,
)


@dataclass(frozen=True)
class HypothesisCheck:
    code: Code
    satisfied: bool
    detail: str

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass(frozen=True)
class SmallScopeEligibility:
    policy_id: str
    eligible_k4: bool
    d_sel: int | None
    residual_states: int | None
    depth_bound: int | None
    checks: tuple[HypothesisCheck, ...]
    disqualifying_reasons: tuple[str, ...]

    def to_dict(self) -> dict:
        return asdict(self)


def _selectors(policy: PolicySpec) -> Iterable[r.Selector]:
    # Each selector contributes its own output coordinate. Expanding a brace
    # choice into multiple coordinates can change the minimal residual machine.
    for group in (policy.read_baseline, policy.read_allow, policy.read_deny,
                  policy.write_allow, policy.write_deny):
        for pattern in group:
            if not isinstance(pattern, str):
                raise TypeError("non-static selector")
            if pattern.startswith("subpath:"):
                yield r.Subpath(pattern.removeprefix("subpath:"))
            elif pattern.startswith("literal:"):
                yield r.Literal(pattern.removeprefix("literal:"))
            else:
                # Do not silently reinterpret a regex capture/backreference
                # pair as a glob with a quoted digit. Literal paths stay exact.
                if _BACKREFERENCE_RE.search(pattern):
                    raise ValueError("backreferences are outside the selector grammar")
                if pattern == "**" or pattern.startswith("**/"):
                    pattern = "/" + pattern
                yield r.Glob(pattern)
    for root in policy.writable_roots():
        yield r.Subpath(root)
    for path in (*policy.protected_canonical_paths, *policy.nonexistent_targets):
        yield r.Literal(path)


def classify_small_scope_eligibility(
    policy: PolicySpec,
    *,
    existential_snapshot: bool = True,
    reachability_closed: bool = True,
    quotient_closed: bool = True,
    dynamic_predicates: bool = False,
    contraction_closed: bool = True,
    acyclic: bool = True,
    finite_writable_roots: bool = True,
    finite_mount_anchors: bool = True,
    symlink_bound: int | None = 40,
    plan_local: bool = True,
    property_name: str = "P1",
    single_target: bool = True,
    depth_only_budgets: bool = True,
    operations: Iterable[str] = MODELED_OPERATIONS,
) -> SmallScopeEligibility:
    """Check all five groups even when the selector grammar is unsupported."""
    machine = None
    if not dynamic_predicates:
        try:
            machine = r.ResidualAutomaton(_selectors(policy))
        except (ValueError, TypeError):
            # Do not echo opaque selector text into an anonymous report.
            pass

    checks: list[HypothesisCheck] = []

    def check(code: Code, success: str, *conditions: tuple[bool, str]) -> None:
        failures = [reason for ok, reason in conditions if not ok]
        checks.append(HypothesisCheck(code, not failures, ", ".join(failures) or success))

    check("H1", "Existential reachability closure",
          (existential_snapshot, "fixed initial snapshot"),
          (reachability_closed, "admissibility lacks reachability closure"))
    check("H2", "Quotient closure and finite selector grammar",
          (quotient_closed, "subtree deletion unavailable"),
          (machine is not None, "dynamic or unsupported selector"))
    check("H3", "Contraction closure on finite acyclic trees",
          (contraction_closed, "residual contraction unavailable"),
          (acyclic, "cyclic directory structure"),
          (finite_writable_roots, "unbounded writable roots"),
          (finite_mount_anchors, "unbounded mount anchors"),
          (type(symlink_bound) is int and symlink_bound >= 0, "invalid symlink bound"))
    check("H4", "Local plan and single-target property",
          (plan_local, "nonlocal preparation"),
          (property_name in ("P1", "P2", "P3"), "unsupported property"),
          (single_target, "coupled targets"))
    check("H5", "Depth budgets and modeled operations",
          (depth_only_budgets, "non-depth enumeration budget"),
          (all(op in MODELED_OPERATIONS for op in operations), "unmodeled operation"))

    reasons = tuple(f"{c.code} {c.detail}" for c in checks if not c.satisfied)
    return SmallScopeEligibility(
        policy.name, not reasons, machine.d_sel if machine else None,
        machine.state_count if machine else None,
        machine.d_sel + 2 if machine and not reasons else None,
        tuple(checks), reasons,
    )


def summarize_eligibility(reports: Iterable[SmallScopeEligibility]) -> dict:
    """Keep integer numerators and a shared denominator even for recurring decimals."""
    items = tuple(reports)
    total = len(items)
    eligible = sum(x.eligible_k4 for x in items)
    counts = {code: sum(c.satisfied for x in items for c in x.checks if c.code == code)
              for code in get_args(Code)}
    return {
        "total": total, "eligible": eligible,
        "eligible_percent": 100 * eligible / total if total else None,
        "pass_counts": counts,
        "pass_rates": {key: n / total if total else None for key, n in counts.items()},
    }
