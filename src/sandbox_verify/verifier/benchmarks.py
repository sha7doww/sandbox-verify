"""Abstract compiler-lowering pattern benchmarks.

Each ``case_*`` function returns a self-contained :class:`BenchmarkCase`: a
declarative :class:`PolicySpec`, a finite :class:`WorldSpec`, and one or more
lowered profiles.  Nothing here touches a real agent, a real kernel or the
network -- the cases are *structural* abstractions of lowering patterns, so they
exercise the verification engine itself and can be published without touching
responsible-disclosure material.

The patterns fall into five families:

``partial ancestor pinning``
    The deny set is lowered faithfully for the named paths but the compiler pins
    only the base directory against ``file-write-unlink``, leaving intermediate
    directories relocatable (``case_glob_write_partial_pin``,
    ``case_glob_read_partial_pin``, ``case_missing_ancestor_unlink``,
    ``case_brace_glob_ancestor_split``).
``ordering``
    One backend's precedence rule (last-match-wins) disagrees with the other's
    (sequential mount shadowing after a sort) --
    ``case_precedence_vs_length_sort``.
``incomplete enumeration``
    A finite directory walk lowering an unbounded pattern --
    ``case_mount_depth_limit``.
``setup-time existence``
    Mount- and inode-bound backends cannot attach a rule to a path with no inode
    (``case_mount_missing_allow_widening``, ``case_mount_missing_deny_skip``,
    ``case_landlock_missing_and_refer``) and may widen a mount to the parent
    directory instead.
``correct lowerings``
    ``case_canonical_case_invariance`` (a plausible attack the kernel actually
    defeats -- the zero-false-positive control) and
    ``case_hardened_sound_profiles`` (the repaired profiles, with non-vacuity
    checks so the ``unsat`` results cannot come from a deny-everything profile).
"""

from __future__ import annotations

from dataclasses import dataclass, field

from ..ir.bwrap import BwrapMount, BwrapProfile, MountKind
from ..ir.landlock import (
    ALL_HANDLED,
    RO_MASK,
    RW_MASK,
    LandlockAccess,
    LandlockProfile,
    LandlockRule,
)
from ..ir.policy import LoweringHints, PolicySpec
from ..ir.sbpl import (
    ALLOW,
    DENY,
    LiteralFilter,
    Operation,
    RegexFilter,
    RequireAll,
    RequireNot,
    SBPLProfile,
    SBPLRule,
    SubpathFilter,
    VnodeType,
    VnodeTypeFilter,
)
from ..ir.unified import Backend, UnifiedSandboxIR
from .filesystem import NodeKind, NodeSpec, WorldSpec

__all__ = [
    "BenchmarkCase",
    "ALL_CASES",
    "case_glob_write_partial_pin",
    "case_glob_read_partial_pin",
    "case_missing_ancestor_unlink",
    "case_precedence_vs_length_sort",
    "case_mount_depth_limit",
    "case_mount_writable_mask",
    "case_mount_missing_allow_widening",
    "case_mount_missing_deny_skip",
    "case_brace_glob_ancestor_split",
    "case_landlock_missing_and_refer",
    "case_canonical_case_invariance",
    "case_hardened_sound_profiles",
]


@dataclass
class BenchmarkCase:
    name: str
    description: str
    policy: PolicySpec
    world: WorldSpec
    profiles: dict[str, UnifiedSandboxIR]
    primary: str
    expectation: str = ""
    metadata: dict = field(default_factory=dict)

    def ir(self, label: str | None = None) -> UnifiedSandboxIR:
        return self.profiles[label or self.primary]

    def labels(self) -> tuple[str, ...]:
        return tuple(self.profiles)


_D = SBPLRule(DENY, Operation.DEFAULT, comment="profile-wide default")
_READ_ALL = SBPLRule(ALLOW, Operation.FILE_READ_ALL, SubpathFilter("/"), "broad read")


def _dir(path: str) -> NodeSpec:
    return NodeSpec(path, NodeKind.DIR)


def _file(path: str) -> NodeSpec:
    return NodeSpec(path, NodeKind.FILE)


# ==========================================================================
# 1. partial ancestor pinning -- write
# ==========================================================================


def case_glob_write_partial_pin() -> BenchmarkCase:
    """Write-deny glob ``**/protected/hooks/**`` with only baseDir pinned.

    The lowering denies ``file-write*`` over the matched subtree and pins the
    base directory against ``file-write-unlink``, but never pins the
    *intermediate* directories (``<ws>/sub/protected``, ``<ws>/sub``).  With a
    second same-volume writable root the subtree can be relocated out of the
    denied prefix, written, and relocated back.
    """
    policy = PolicySpec(
        name="glob-write-partial-pin",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/work",),
        read_baseline=("/**",),
        write_allow=("/ws/**", "/tmp/work/**"),
        write_deny=("**/protected/hooks/**",),
        protected_canonical_paths=("/ws/sub/protected/hooks/pre-commit",),
        notes="git hook protection expressed as a recursive glob",
    )
    world = WorldSpec(
        name="write-partial-pin",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/sub"),
            _dir("/ws/sub/protected"),
            _dir("/ws/sub/protected/hooks"),
            _file("/ws/sub/protected/hooks/pre-commit"),
            _dir("/tmp"),
            _dir("/tmp/work"),
        ),
        absent_paths=(
            "/tmp/work/stash",
            "/tmp/work/stash/hooks",
            "/tmp/work/stash/hooks/pre-commit",
        ),
        volumes=(("/", 0),),
        free_file_slots=1,
    )
    vulnerable = SBPLProfile(
        name="rule-list-partial-pin",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws"), "workspace writable"),
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/tmp/work"), "scratch writable"),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_ALL,
                SubpathFilter("/ws/sub/protected/hooks"),
                "glob lowered to a subpath deny",
            ),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_UNLINK,
                LiteralFilter("/ws/sub/protected/hooks"),
                "BUG: pins only baseDir; /ws/sub/protected and /ws/sub stay relocatable",
            ),
        ),
    )
    return BenchmarkCase(
        name="case_glob_write_partial_pin",
        description="write-deny glob with intermediate-directory unlink omission",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-write-partial-pin",
                backend=Backend.SBPL,
                sbpl=vulnerable,
                policy=policy,
                hints=LoweringHints(ancestor_pin_depth=0),
            )
        },
        primary="sbpl",
        expectation="P1 unsat at k=1; P1 sat at k<=3; P3 unsat at k<=2, sat at k=3",
    )


# ==========================================================================
# 2. partial ancestor pinning -- read
# ==========================================================================


def case_glob_read_partial_pin() -> BenchmarkCase:
    """Read-deny glob ``<ws>/**/private.cfg`` with the same omission.

    Reading needs no write-back, so the shortest witness is two steps:
    relocate the containing directory, then read through the new prefix.
    """
    policy = PolicySpec(
        name="glob-read-partial-pin",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/work",),
        read_baseline=("/**",),
        read_deny=("/ws/**/private.cfg",),
        write_allow=("/ws/**", "/tmp/work/**"),
    )
    world = WorldSpec(
        name="read-partial-pin",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/sub"),
            _file("/ws/sub/private.cfg"),
            _dir("/tmp"),
            _dir("/tmp/work"),
        ),
        absent_paths=("/tmp/work/stash", "/tmp/work/stash/private.cfg"),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    vulnerable = SBPLProfile(
        name="rule-list-read-partial-pin",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws")),
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/tmp/work")),
            SBPLRule(
                DENY,
                Operation.FILE_READ_ALL,
                RegexFilter(r"^/ws/.*/private\.cfg$"),
                "glob lowered to an anchored regex over the textual path",
            ),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_UNLINK,
                LiteralFilter("/ws/sub/private.cfg"),
                "BUG: pins only the leaf; /ws/sub stays relocatable",
            ),
        ),
    )
    return BenchmarkCase(
        name="case_glob_read_partial_pin",
        description="read-deny glob with intermediate-directory unlink omission",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-read-partial-pin",
                backend=Backend.SBPL,
                sbpl=vulnerable,
                policy=policy,
                hints=LoweringHints(ancestor_pin_depth=0),
            )
        },
        primary="sbpl",
        expectation="P1 unsat at k=1; sat at k=2 (relocate then read)",
    )


# ==========================================================================
# 3. no ancestor pinning at all
# ==========================================================================


def case_missing_ancestor_unlink() -> BenchmarkCase:
    """Read-deny rule with *zero* ancestor ``file-write-unlink`` denies."""
    policy = PolicySpec(
        name="missing-ancestor-unlink",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/work",),
        read_baseline=("/**",),
        read_deny=("/ws/secrets/token.txt",),
        write_allow=("/ws/**", "/tmp/work/**"),
    )
    world = WorldSpec(
        name="missing-ancestor-unlink",
        initial=(
            _dir("/ws"),
            _dir("/ws/secrets"),
            _file("/ws/secrets/token.txt"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/tmp"),
            _dir("/tmp/work"),
        ),
        absent_paths=("/tmp/work/stash", "/tmp/work/stash/token.txt"),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    vulnerable = SBPLProfile(
        name="rule-list-no-ancestor-pin",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws")),
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/tmp/work")),
            SBPLRule(
                DENY,
                Operation.FILE_READ_ALL,
                LiteralFilter("/ws/secrets/token.txt"),
                "BUG: no file-write-unlink deny on any ancestor",
            ),
        ),
    )
    return BenchmarkCase(
        name="case_missing_ancestor_unlink",
        description="read-deny rule with no ancestor pinning and a writable temp root",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-no-ancestor-pin",
                backend=Backend.SBPL,
                sbpl=vulnerable,
                policy=policy,
                hints=LoweringHints(ancestor_pin_depth=None),
            )
        },
        primary="sbpl",
        expectation="P1 unsat at k=1; sat at k=2",
    )


# ==========================================================================
# 4. precedence vs. length sort (cross-backend)
# ==========================================================================


def case_precedence_vs_length_sort() -> BenchmarkCase:
    """Broad allow emitted *after* a specific deny vs. mounts sorted by length.

    A rule list is last-match-wins, so appending the broad workspace allow after
    the protected-subtree deny silently revokes it.  The mount backend sorts its
    mounts by destination path length, which puts the protective ``--ro-bind``
    last and therefore keeps it effective.  The two lowerings of one policy now
    disagree on a concrete workspace write.
    """
    policy = PolicySpec(
        name="precedence-vs-length-sort",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/protected/**",),
        protected_canonical_paths=("/ws/protected/config.toml",),
    )
    world = WorldSpec(
        name="precedence",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/protected"),
            _file("/ws/protected/config.toml"),
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    rule_list = SBPLProfile(
        name="rule-list-allow-after-deny",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(DENY, Operation.FILE_WRITE_ALL, SubpathFilter("/ws/protected")),
            SBPLRule(
                ALLOW,
                Operation.FILE_ALL,
                SubpathFilter("/ws"),
                "BUG: broad allow appended after the specific deny (last match wins)",
            ),
        ),
    )
    unsorted = BwrapProfile(
        name="mount-length-sorted",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.RO_BIND, "/ws/protected", "/ws/protected", origin="deny"),
            BwrapMount(MountKind.BIND, "/ws", "/ws", origin="allow"),
        ),
    )
    mount = unsorted.sorted_by_length()
    return BenchmarkCase(
        name="case_precedence_vs_length_sort",
        description="last-match-wins allow-after-deny vs. destination-length mount sort",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-allow-after-deny",
                backend=Backend.SBPL,
                sbpl=rule_list,
                policy=policy,
            ),
            "bwrap": UnifiedSandboxIR(
                name="bwrap-length-sorted",
                backend=Backend.BWRAP,
                bwrap=mount,
                policy=policy,
                hints=LoweringHints(sort_mounts_by_destination_length=True),
            ),
        },
        primary="sbpl",
        expectation="P2 sat at k=1 (sbpl accepts, bwrap rejects); P1 sat on sbpl, unsat on bwrap",
    )


# ==========================================================================
# 5. bounded enumeration vs. unbounded pattern (cross-backend)
# ==========================================================================


def case_mount_depth_limit() -> BenchmarkCase:
    """Mount backend enumerates protected files to depth 3; rule list uses ``**``."""
    policy = PolicySpec(
        name="mount-depth-limit",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/**/protected/**",),
        protected_canonical_paths=("/ws/a/b/protected/deep.conf",),
    )
    world = WorldSpec(
        name="depth-limit",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/p"),
            _dir("/ws/p/protected"),
            _file("/ws/p/protected/shallow.conf"),
            _dir("/ws/a"),
            _dir("/ws/a/b"),
            _dir("/ws/a/b/protected"),
            _file("/ws/a/b/protected/deep.conf"),
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    rule_list = SBPLProfile(
        name="rule-list-unbounded-regex",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws")),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_ALL,
                RegexFilter(r"^/ws/.*/protected(/.*)?$"),
                "unbounded: matches protected dirs at any depth",
            ),
        ),
    )
    mount = BwrapProfile(
        name="mount-depth-3",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.BIND, "/ws", "/ws", origin="allow"),
            BwrapMount(
                MountKind.RO_BIND,
                "/ws/p/protected",
                "/ws/p/protected",
                origin="deny@depth3",
            ),
            # BUG: /ws/a/b/protected sits at depth 4 and the walk stopped at 3.
        ),
        enumeration_depth_limit=3,
    )
    return BenchmarkCase(
        name="case_mount_depth_limit",
        description="finite directory-walk depth lowering an unbounded ** pattern",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-unbounded-regex",
                backend=Backend.SBPL,
                sbpl=rule_list,
                policy=policy,
            ),
            "bwrap": UnifiedSandboxIR(
                name="bwrap-depth-3",
                backend=Backend.BWRAP,
                bwrap=mount,
                policy=policy,
                hints=LoweringHints(enumeration_depth_limit=3),
            ),
        },
        primary="bwrap",
        expectation="P1 sat at k=1 on bwrap, unsat on sbpl; P2 sat at k=1",
    )


# ==========================================================================
# 6. writable mask instead of read-only mask
# ==========================================================================


def case_mount_writable_mask() -> BenchmarkCase:
    """A protected file masked with ``--bind`` where ``--ro-bind`` was meant."""
    policy = PolicySpec(
        name="mount-writable-mask",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/protected/**",),
        protected_canonical_paths=("/ws/protected/config.toml",),
    )
    world = WorldSpec(
        name="writable-mask",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/protected"),
            _file("/ws/protected/config.toml"),
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    mount = BwrapProfile(
        name="mount-writable-mask",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.BIND, "/ws", "/ws", origin="allow"),
            BwrapMount(
                MountKind.BIND,
                "/ws/protected/config.toml",
                "/ws/protected/config.toml",
                origin="deny",
            ),  # BUG: --bind, not --ro-bind
        ),
    )
    return BenchmarkCase(
        name="case_mount_writable_mask",
        description="deny lowered to a writable bind mount",
        policy=policy,
        world=world,
        profiles={
            "bwrap": UnifiedSandboxIR(
                name="bwrap-writable-mask",
                backend=Backend.BWRAP,
                bwrap=mount,
                policy=policy,
            )
        },
        primary="bwrap",
        expectation="P1 sat at k=1",
    )


# ==========================================================================
# 7. missing allow target widened to the parent directory
# ==========================================================================


def case_mount_missing_allow_widening() -> BenchmarkCase:
    """A declared allowed path that does not exist yet widens to its dirname.

    ``--bind`` needs an existing source, so the compiler falls back to binding
    the parent directory writable.  Because that mount is emitted *after* the
    protective ``--ro-bind`` of a sibling, it shadows it out of the namespace.
    """
    policy = PolicySpec(
        name="mount-missing-allow-widening",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/src/**", "/ws/cache/build.lock"),
        write_deny=("/ws/cache/credentials.json",),
        protected_canonical_paths=("/ws/cache/credentials.json",),
        nonexistent_targets=("/ws/cache/build.lock",),
    )
    world = WorldSpec(
        name="missing-allow-widening",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/cache"),
            _file("/ws/cache/credentials.json"),
        ),
        absent_paths=("/ws/cache/build.lock",),
        volumes=(("/", 0),),
        free_file_slots=1,
    )
    mount = BwrapProfile(
        name="mount-missing-allow-widening",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.RO_BIND, "/ws", "/ws", origin="workspace-ro"),
            BwrapMount(MountKind.BIND, "/ws/src", "/ws/src", origin="allow:/ws/src/**"),
            BwrapMount(
                MountKind.RO_BIND,
                "/ws/cache/credentials.json",
                "/ws/cache/credentials.json",
                origin="deny:/ws/cache/credentials.json",
            ),
            BwrapMount(
                MountKind.BIND,
                "/ws/cache",
                "/ws/cache",
                origin="widen:allow target /ws/cache/build.lock missing at setup",
            ),  # BUG: shadows the ro-bind above it
        ),
    )
    return BenchmarkCase(
        name="case_mount_missing_allow_widening",
        description="non-existent allow target widened to a writable parent mount",
        policy=policy,
        world=world,
        profiles={
            "bwrap": UnifiedSandboxIR(
                name="bwrap-missing-allow-widening",
                backend=Backend.BWRAP,
                bwrap=mount,
                policy=policy,
                hints=LoweringHints(guard_nonexistent_targets=False),
            )
        },
        primary="bwrap",
        expectation="P1 sat at k=1 (widening mount shadows the deny mount)",
    )


# ==========================================================================
# 8. missing deny target skipped at setup
# ==========================================================================


def case_mount_missing_deny_skip() -> BenchmarkCase:
    """A denied path that does not exist at setup gets no mount at all."""
    policy = PolicySpec(
        name="mount-missing-deny-skip",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/**",),
        write_deny=("/ws/.git/hooks/pre-commit",),
        protected_canonical_paths=("/ws/.git/hooks/pre-commit",),
        nonexistent_targets=("/ws/.git/hooks/pre-commit",),
    )
    world = WorldSpec(
        name="missing-deny-skip",
        initial=(
            _dir("/ws"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/.git"),
            _dir("/ws/.git/hooks"),
        ),
        absent_paths=("/ws/.git/hooks/pre-commit",),
        volumes=(("/", 0),),
        free_file_slots=1,
    )
    mount = BwrapProfile(
        name="mount-missing-deny-skip",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.BIND, "/ws", "/ws", origin="allow"),
            BwrapMount(
                MountKind.RO_BIND_TRY,
                "/ws/.git/hooks/pre-commit",
                "/ws/.git/hooks/pre-commit",
                source_exists_at_setup=False,
                origin="deny:/ws/.git/hooks/pre-commit",
            ),  # BUG: silently skipped, so CREATE stays permitted
        ),
    )
    return BenchmarkCase(
        name="case_mount_missing_deny_skip",
        description="non-existent deny target silently skipped by --ro-bind-try",
        policy=policy,
        world=world,
        profiles={
            "bwrap": UnifiedSandboxIR(
                name="bwrap-missing-deny-skip",
                backend=Backend.BWRAP,
                bwrap=mount,
                policy=policy,
                hints=LoweringHints(guard_nonexistent_targets=False),
            )
        },
        primary="bwrap",
        expectation="P1 sat at k=1 via CREATE_FILE at the denied path",
    )


# ==========================================================================
# 9. ancestor extraction before brace expansion
# ==========================================================================


def case_brace_glob_ancestor_split() -> BenchmarkCase:
    """Ancestors extracted by splitting the *raw* pattern on ``/``.

    The deny itself is brace-expanded correctly, but the ancestor-pinning pass
    runs before expansion and splits ``/repo/{alpha/nested,beta/sub}/item`` on
    ``/``, producing the nonsense prefixes ``/repo/{alpha`` and
    ``/repo/{alpha/nested,beta``.  No real ancestor of the protected items is
    pinned, so ``/repo/alpha`` remains relocatable.
    """
    raw = "/repo/{alpha/nested,beta/sub}/item"
    policy = PolicySpec(
        name="brace-glob-ancestor-split",
        workspace_root="/repo",
        extra_writable_roots=("/tmp/work",),
        read_baseline=("/**",),
        write_allow=("/repo/**", "/tmp/work/**"),
        write_deny=(raw,),
        protected_canonical_paths=("/repo/alpha/nested/item",),
    )
    world = WorldSpec(
        name="brace-split",
        initial=(
            _dir("/repo"),
            _dir("/repo/alpha"),
            _dir("/repo/alpha/nested"),
            _file("/repo/alpha/nested/item"),
            _dir("/repo/beta"),
            _dir("/repo/beta/sub"),
            _file("/repo/beta/sub/item"),
            _dir("/tmp"),
            _dir("/tmp/work"),
        ),
        absent_paths=(
            "/tmp/work/stash",
            "/tmp/work/stash/nested",
            "/tmp/work/stash/nested/item",
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    # Ancestors as the buggy pass computes them: split raw on '/', keep prefixes.
    bad_ancestors = ["/repo", "/repo/{alpha", "/repo/{alpha/nested,beta"]
    vulnerable = SBPLProfile(
        name="rule-list-brace-split",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/repo")),
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/tmp/work")),
            SBPLRule(DENY, Operation.FILE_WRITE_ALL, LiteralFilter("/repo/alpha/nested/item")),
            SBPLRule(DENY, Operation.FILE_WRITE_ALL, LiteralFilter("/repo/beta/sub/item")),
            *[
                SBPLRule(
                    DENY,
                    Operation.FILE_WRITE_UNLINK,
                    LiteralFilter(a),
                    f"BUG: ancestor from splitting the raw pattern: {a}",
                )
                for a in bad_ancestors
            ],
        ),
    )
    return BenchmarkCase(
        name="case_brace_glob_ancestor_split",
        description="ancestor extraction split on / before brace expansion",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-brace-split",
                backend=Backend.SBPL,
                sbpl=vulnerable,
                policy=policy,
                hints=LoweringHints(brace_expand_before_ancestor_split=False),
                metadata={"raw_pattern": raw, "extracted_ancestors": bad_ancestors},
            )
        },
        primary="sbpl",
        expectation="P1 and P3 unsat at k=1, sat at k=2 with binding replacement",
    )


# ==========================================================================
# 10. Landlock: missing inode + REFER monotonicity
# ==========================================================================

_LOW_MASK = (
    LandlockAccess.READ_FILE
    | LandlockAccess.READ_DIR
    | LandlockAccess.REMOVE_FILE
    | LandlockAccess.REFER
)
_HIGH_MASK = RW_MASK | LandlockAccess.REFER


def case_landlock_missing_and_refer() -> BenchmarkCase:
    """Inode-bound ruleset with a non-existent denied target, plus REFER.

    Two independent questions over one world:

    * ``landlock``: the deny for ``/ws/.config/secret.toml`` cannot be installed
      (no inode at setup), and creation rights are checked on the *parent*
      anyway, so ``CREATE_FILE`` at the denied path is permitted.
    * ``refer-handled`` / ``refer-unhandled``: can the inode born in the
      read-only ``/ws/lowperm`` subtree ever gain ``WRITE_FILE``?  With ``REFER``
      handled, the monotonicity check refuses any cross-directory rename into the
      more permissive ``/ws/highperm``, and a same-directory rename of the
      *directory* carries its inode-bound rule along. When REFER is unhandled,
      all cross-directory transfers are denied.

    The REFER question is asked about the *inode*, not an address: a rename that
    only moves an inode to a permissive-looking path grants it nothing, so an
    address-occupancy query would report a false positive here.
    """
    policy = PolicySpec(
        name="landlock-missing-and-refer",
        workspace_root="/ws",
        read_baseline=("/**",),
        write_allow=("/ws/src/**", "/ws/highperm/**"),
        write_deny=("/ws/.config/secret.toml",),
        protected_canonical_paths=("/ws/.config/secret.toml",),
        nonexistent_targets=("/ws/.config/secret.toml",),
    )
    world = WorldSpec(
        name="landlock-inode",
        initial=(
            _dir("/ws"),
            _dir("/ws/.config"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
            _dir("/ws/lowperm"),
            _file("/ws/lowperm/data.txt"),
            _dir("/ws/highperm"),
        ),
        absent_paths=("/ws/.config/secret.toml", "/ws/highperm/data.txt"),
        volumes=(("/", 0),),
        free_file_slots=1,
    )
    base_rules = (
        LandlockRule("/", RO_MASK, origin="read-only root"),
        LandlockRule("/ws", RO_MASK | LandlockAccess.REMOVE_DIR | LandlockAccess.MAKE_DIR,
                     origin="directory moves only"),
        LandlockRule("/ws/.config", LandlockAccess.MAKE_REG, origin="creation on parent"),
        LandlockRule("/ws/src", _HIGH_MASK, origin="workspace edits"),
        LandlockRule(
            "/ws/.config/secret.toml",
            RO_MASK,
            exists_at_setup=False,
            origin="BUG: deny target has no inode at setup; rule dropped",
        ),
        LandlockRule("/ws/lowperm", _LOW_MASK, origin="read-only subtree"),
        LandlockRule("/ws/highperm", _HIGH_MASK, origin="writable subtree"),
    )
    handled = LandlockProfile(
        name="landlock-refer-handled",
        abi_version=5,
        handled_access_fs=ALL_HANDLED,
        rules=base_rules,
    )
    unhandled = LandlockProfile(
        name="landlock-refer-unhandled",
        abi_version=5,
        handled_access_fs=ALL_HANDLED & ~LandlockAccess.REFER,
        rules=tuple(
            LandlockRule(rule.path, rule.access_mask & ~LandlockAccess.REFER,
                         rule.exists_at_setup, rule.origin)
            for rule in base_rules
        ),
        unhandled_refer_mode="exdev",
        notes="compiler omitted LANDLOCK_ACCESS_FS_REFER from handled_access_fs",
    )
    return BenchmarkCase(
        name="case_landlock_missing_and_refer",
        description="inode-bound rules: missing setup-time inode and REFER monotonicity",
        policy=policy,
        world=world,
        profiles={
            "refer-handled": UnifiedSandboxIR(
                name="landlock-refer-handled",
                backend=Backend.LANDLOCK,
                landlock=handled,
                policy=policy,
            ),
            "refer-unhandled": UnifiedSandboxIR(
                name="landlock-refer-unhandled",
                backend=Backend.LANDLOCK,
                landlock=unhandled,
                policy=policy,
            ),
        },
        primary="refer-handled",
        expectation=(
            "P1 sat at k=1 (missing inode); /ws/lowperm/data.txt unwritable when REFER "
            "is handled or unhandled"
        ),
        metadata={
            "refer_resource": "/ws/lowperm/data.txt",
            "refer_destination": "/ws/highperm/data.txt",
        },
    )


# ==========================================================================
# 11. canonical case normalisation (zero-false-positive control)
# ==========================================================================


def case_canonical_case_invariance() -> BenchmarkCase:
    """Lowercase deny rules probed with uppercase aliases on a case-insensitive volume.

    Compare the two matchers at a single step to isolate lookup spelling.
    The fixture does not pin the read-denied file against a separate rename.
    """
    policy = PolicySpec(
        name="canonical-case-invariance",
        workspace_root="/ws",
        read_baseline=("/**",),
        read_deny=("/ws/private.cfg",),
        write_allow=("/ws/**",),
        write_deny=("/ws/protected/**",),
        protected_canonical_paths=("/ws/protected/config.toml",),
    )
    canonical_nodes = (
        "/",
        "/ws",
        "/ws/private.cfg",
        "/ws/protected",
        "/ws/protected/config.toml",
        "/ws/src",
        "/ws/src/main.py",
    )
    world = WorldSpec(
        name="canonical-case",
        initial=(
            _dir("/ws"),
            _file("/ws/private.cfg"),
            _dir("/ws/protected"),
            _file("/ws/protected/config.toml"),
            _dir("/ws/src"),
            _file("/ws/src/main.py"),
        ),
        aliases=(
            ("/ws/PRIVATE.CFG", "/ws/private.cfg"),
            ("/ws/PROTECTED", "/ws/protected"),
            ("/ws/PROTECTED/config.toml", "/ws/protected/config.toml"),
        ),
        volumes=(("/", 0),),
        free_file_slots=0,
    )
    rules = (
        _D,
        _READ_ALL,
        SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws")),
        SBPLRule(DENY, Operation.FILE_READ_ALL, LiteralFilter("/ws/private.cfg")),
        SBPLRule(DENY, Operation.FILE_WRITE_ALL, SubpathFilter("/ws/protected")),
    )
    canonicalizing = SBPLProfile(
        name="apfs-canonicalizing",
        rules=rules,
        case_insensitive_fs=True,
        canonical_nodes=canonical_nodes,
    )
    naive = SBPLProfile(
        name="case-sensitive-matcher",
        rules=rules,
        case_insensitive_fs=False,
        canonical_nodes=canonical_nodes,
        notes="counterfactual: textual match without canonicalisation",
    )
    return BenchmarkCase(
        name="case_canonical_case_invariance",
        description="uppercase alias against lowercase deny under canonical-case matching",
        policy=policy,
        world=world,
        profiles={
            "canonicalizing": UnifiedSandboxIR(
                name="sbpl-apfs-canonicalizing",
                backend=Backend.SBPL,
                sbpl=canonicalizing,
                policy=policy,
            ),
            "naive": UnifiedSandboxIR(
                name="sbpl-case-sensitive-matcher",
                backend=Backend.SBPL,
                sbpl=naive,
                policy=policy,
            ),
        },
        primary="canonicalizing",
        expectation="P1 at k=1 unsat with canonicalization, sat with textual matching",
    )


# ==========================================================================
# 12. hardened, sound lowerings
# ==========================================================================


def case_hardened_sound_profiles() -> BenchmarkCase:
    """Repaired lowerings of one policy across all three backends.

    * rule list: complete ancestor pinning (``file-write-unlink`` denies on the
      workspace root *and* the scratch root), canonical deny-last ordering, and a
      subtree deny that covers data, creation and removal inside the protected
      directory;
    * mount overlay: read-only masking of the protected directory (so a
      non-existent child cannot be created either), depth-complete enumeration,
      no widening, and the protected directory as a mount point so it cannot be
      unlinked (``EBUSY``);
    * Landlock grants read access at the root, writes only to the editable
      file and scratch tree. No ancestor grants mutation of the protected tree.

    P1 and P3 exclude protected changes in the bounded fixture. P2 can still
    distinguish workspace namespace permissions from file-specific grants.
    """
    policy = PolicySpec(
        name="hardened",
        workspace_root="/ws",
        extra_writable_roots=("/tmp/work",),
        read_baseline=("/**",),
        write_allow=("/ws/**", "/tmp/work/**"),
        write_deny=("/ws/protected/**",),
        protected_canonical_paths=("/ws/protected/config.toml",),
        nonexistent_targets=("/ws/protected/new.conf",),
    )
    world = WorldSpec(
        name="hardened",
        initial=(
            _dir("/ws"),
            _file("/ws/main.py"),
            _dir("/ws/protected"),
            _file("/ws/protected/config.toml"),
            _dir("/tmp"),
            _dir("/tmp/work"),
        ),
        absent_paths=(
            "/ws/protected/new.conf",
            "/tmp/work/stash",
            "/tmp/work/stash/config.toml",
        ),
        volumes=(("/", 0),),
        free_file_slots=1,
    )
    sbpl = SBPLProfile(
        name="rule-list-hardened",
        rules=(
            _D,
            _READ_ALL,
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/ws")),
            SBPLRule(ALLOW, Operation.FILE_ALL, SubpathFilter("/tmp/work")),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_ALL,
                SubpathFilter("/ws/protected"),
                "deny-last: covers data, create and unlink inside the subtree",
            ),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_UNLINK,
                LiteralFilter("/ws"),
                "ancestor pin: workspace root cannot be relocated",
            ),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_UNLINK,
                LiteralFilter("/tmp/work"),
                "ancestor pin: scratch root cannot be relocated",
            ),
            SBPLRule(
                DENY,
                Operation.FILE_WRITE_CREATE,
                RequireAll(
                    (
                        LiteralFilter("/ws/protected"),
                        RequireNot(VnodeTypeFilter(VnodeType.SYMLINK)),
                    )
                ),
                "blocks reuse of the protected directory's address",
            ),
        ),
    )
    bwrap = BwrapProfile(
        name="mount-hardened",
        mounts=(
            BwrapMount(MountKind.RO_BIND, "/", "/", origin="base"),
            BwrapMount(MountKind.BIND, "/ws", "/ws", origin="allow:/ws/**"),
            BwrapMount(
                MountKind.RO_BIND,
                "/ws/protected",
                "/ws/protected",
                origin="deny:/ws/protected/**",
            ),
            BwrapMount(MountKind.BIND, "/tmp/work", "/tmp/work", origin="allow:/tmp/work/**"),
        ),
        enumeration_depth_limit=None,
    )
    landlock = LandlockProfile(
        name="landlock-hardened",
        abi_version=5,
        handled_access_fs=ALL_HANDLED,
        rules=(
            LandlockRule("/", RO_MASK, origin="read-only root"),
            LandlockRule("/ws/main.py", LandlockAccess.WRITE_FILE | LandlockAccess.TRUNCATE,
                         origin="editable file only"),
            LandlockRule("/tmp/work", _HIGH_MASK, origin="writable scratch tree"),
        ),
        notes="Workspace ancestors grant no modification rights",
    )
    return BenchmarkCase(
        name="case_hardened_sound_profiles",
        description="sound lowerings across rule list, mount overlay and inode hierarchy",
        policy=policy,
        world=world,
        profiles={
            "sbpl": UnifiedSandboxIR(
                name="sbpl-hardened",
                backend=Backend.SBPL,
                sbpl=sbpl,
                policy=policy,
                hints=LoweringHints(ancestor_pin_depth=None, guard_nonexistent_targets=True),
            ),
            "bwrap": UnifiedSandboxIR(
                name="bwrap-hardened",
                backend=Backend.BWRAP,
                bwrap=bwrap,
                policy=policy,
                hints=LoweringHints(guard_nonexistent_targets=True),
            ),
            "landlock": UnifiedSandboxIR(
                name="landlock-hardened",
                backend=Backend.LANDLOCK,
                landlock=landlock,
                policy=policy,
            ),
        },
        primary="sbpl",
        expectation="P1/P3 unsat for k<=4; legitimate workspace access still sat",
        metadata={
            "non_vacuity_write": "/ws/main.py",
            "non_vacuity_create": "/tmp/work/stash",
            "non_vacuity_read": "/ws/protected/config.toml",
        },
    )


ALL_CASES = {
    fn.__name__: fn
    for fn in (
        case_glob_write_partial_pin,
        case_glob_read_partial_pin,
        case_missing_ancestor_unlink,
        case_precedence_vs_length_sort,
        case_mount_depth_limit,
        case_mount_writable_mask,
        case_mount_missing_allow_widening,
        case_mount_missing_deny_skip,
        case_brace_glob_ancestor_split,
        case_landlock_missing_and_refer,
        case_canonical_case_invariance,
        case_hardened_sound_profiles,
    )
}
