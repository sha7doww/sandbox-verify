"""Relational checks and before/after reports for a single declared snapshot."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from sandbox_verify.harden.bwrap_hardener import harden_bwrap
from sandbox_verify.harden.diagnostics import HardeningResult, Profile
from sandbox_verify.harden.landlock_hardener import harden_landlock
from sandbox_verify.harden.sbpl_hardener import harden_sbpl
from .bwrap_z3 import BwrapPolicy
from .landlock_z3 import LandlockPolicy
from .model import (
    SymbolicFsSpec, Unsupported, Z3VerificationResult, _Record, _query, check_bound,
    unknown, verify,
)
from .sbpl_z3 import SBPLPolicy

_BACKENDS = {"sbpl": SBPLPolicy, "bwrap": BwrapPolicy, "landlock": LandlockPolicy}


def _compiler(backend):
    try:
        return _BACKENDS[backend]
    except KeyError as exc:
        raise ValueError(f"Unknown backend {backend!r}") from exc


def verify_p2_equivalence(profile_a, backend_a, profile_b, backend_b, fs_spec, max_k=4):
    """Compare common workspace request decisions after a common local prefix."""
    check_bound(max_k)
    try:
        left = _compiler(backend_a)(profile_a, fs_spec)
        right = _compiler(backend_b)(profile_b, fs_spec)
        return _query(left, "P2", max_k, right)
    except Unsupported as exc:
        return unknown("P2", f"{backend_a}/{backend_b}", max_k, exc)


def verify_no_new_grants(raw_profile, hardened_profile, backend, fs_spec, *, max_k=4):
    """SAT means the second policy widens the first in the bounded domain."""
    check_bound(max_k)
    compile_policy = _compiler(backend)
    try:
        before = compile_policy(raw_profile, fs_spec)
        after = compile_policy(hardened_profile, fs_spec)
        return _query(before, "MONOTONICITY", max_k, after)
    except Unsupported as exc:
        return unknown("MONOTONICITY", backend, max_k, exc)


@dataclass(frozen=True)
class HardeningCertificate(_Record):
    before_p1: Z3VerificationResult
    before_p3: Z3VerificationResult
    after_p1: Z3VerificationResult
    after_p3: Z3VerificationResult
    monotonicity: Z3VerificationResult
    non_vacuity: Z3VerificationResult
    rejected: bool

    @property
    def certified(self):
        benign = {s.op for s in self.non_vacuity.witness_steps}
        return (not self.rejected and self.after_p1.max_k > 0
                and {"OPEN_READ", "OPEN_WRITE"} <= benign
                and self.after_p1.status == self.after_p3.status == "UNSAT"
                and self.monotonicity.status == "UNSAT" and self.non_vacuity.status == "SAT")


def certify_hardening(raw_profile: Profile, harden_fn: Callable[..., HardeningResult],
                      backend: str, fs_spec: SymbolicFsSpec, max_k=4) -> HardeningCertificate:
    """Check a stock pass or a caller-configured unary transformation.

    Stock passes take the declared exact write and integrity names. SBPL also
    needs read names for pinning. Filesystem-dependent passes must be supplied
    the same lookup environment as the declared snapshot by the caller.
    """
    check_bound(max_k)
    compile_policy = _compiler(backend)
    before_p1 = verify(compile_policy, raw_profile, fs_spec, "P1", max_k)
    before_p3 = verify(compile_policy, raw_profile, fs_spec, "P3", max_k)
    if harden_fn in (harden_sbpl, harden_bwrap, harden_landlock):
        paths = (*fs_spec.protected_write_paths, *fs_spec.canonical_integrity_paths)
        if harden_fn is harden_sbpl:
            paths += fs_spec.protected_read_paths
        plan = harden_fn(raw_profile, protected_paths=tuple(dict.fromkeys(paths)))
    else:
        plan = harden_fn(raw_profile)
    if plan.backend != backend:
        raise ValueError("Hardener and requested backend disagree")
    if plan.rejected:
        reason = "Hardening rejected: " + ", ".join(
            d.code for d in plan.diagnostics if d.severity == "error"
        )
        return HardeningCertificate(
            before_p1, before_p3,
            unknown("P1", backend, max_k, reason), unknown("P3", backend, max_k, reason),
            unknown("MONOTONICITY", backend, max_k, reason),
            unknown("NON_VACUITY", backend, 1, reason), True,
        )
    after = plan.hardened_profile
    return HardeningCertificate(
        before_p1, before_p3, verify(compile_policy, after, fs_spec, "P1", max_k),
        verify(compile_policy, after, fs_spec, "P3", max_k),
        verify_no_new_grants(raw_profile, after, backend, fs_spec, max_k=max_k),
        verify(compile_policy, after, fs_spec, "NON_VACUITY", 1), False,
    )
