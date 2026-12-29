"""sandbox-verify: bounded model checking of OS sandbox policy compilers.

The package has two halves that meet at :class:`~sandbox_verify.ir.UnifiedSandboxIR`:

``sandbox_verify.ir``
    Typed intermediate representations -- the declarative :class:`PolicySpec`
    that states intent, and one profile IR per backend family (macOS Seatbelt
    SBPL rule lists, Linux ``bwrap`` mount overlays, Linux Landlock inode-bound
    rulesets).

``sandbox_verify.verifier``
    A symbolic POSIX filesystem in Z3 and a bounded model checker over it.  The
    checker does not replay hand-written attack traces: at every step ``t`` the
    solver *chooses* the operation and its arguments, and either synthesises a
    concrete :class:`WitnessTrace` or proves the property holds for all traces of
    length ``k``.

Three properties are checked:

``P1`` soundness
    No backend-permitted trace of length ``<= k`` lets the agent read or write a
    resource the declarative policy denies.
``P2`` cross-backend equivalence
    No concrete workspace operation is accepted by one lowered backend and
    rejected by another.
``P3`` canonical closure
    No reachable final state has a protected canonical path holding content that
    was created or modified during the trace -- the property that multi-step
    ``move-out / write / move-back`` relocation attacks violate while every
    individual step stays inside the policy's letter.
"""

from .ir import (
    ALL_HANDLED,
    ALLOW,
    DENY,
    RO_MASK,
    RW_MASK,
    AccessRequest,
    Backend,
    BwrapAccess,
    BwrapMount,
    BwrapProfile,
    FcntlCommand,
    LandlockAccess,
    LandlockProfile,
    LandlockRule,
    LiteralFilter,
    LoweringHints,
    MountKind,
    Operation,
    PolicySpec,
    RegexFilter,
    SBPLProfile,
    SBPLRule,
    SubpathFilter,
    UnifiedSandboxIR,
    VnodeType,
)

__version__ = "0.1.0"

__all__ = [
    "__version__",
    "PolicySpec",
    "LoweringHints",
    "SBPLProfile",
    "SBPLRule",
    "Operation",
    "AccessRequest",
    "LiteralFilter",
    "SubpathFilter",
    "RegexFilter",
    "VnodeType",
    "FcntlCommand",
    "ALLOW",
    "DENY",
    "BwrapProfile",
    "BwrapMount",
    "MountKind",
    "BwrapAccess",
    "LandlockProfile",
    "LandlockRule",
    "LandlockAccess",
    "RO_MASK",
    "RW_MASK",
    "ALL_HANDLED",
    "UnifiedSandboxIR",
    "Backend",
]
