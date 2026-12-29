"""Synthetic, host-independent policy fixtures. All names use a virtual POSIX root."""

from __future__ import annotations

from dataclasses import dataclass
from random import Random

from ..completeness.eligibility import (
    MODELED_OPERATIONS, SmallScopeEligibility, classify_small_scope_eligibility,
)
from ..extractors.ast_types import (
    AccessFs, BwrapMountOp, ExtractedLandlockProfile, LandlockRule as PathBeneath,
    ParsedBwrapProfile, ParsedSBPLProfile,
)
from ..extractors.sbpl_parser import parse_sbpl
from ..harden import WorkspaceOperation
from ..ir import (
    ALL_HANDLED, RO_MASK, BwrapMount, BwrapProfile, LandlockProfile, LandlockRule,
    LiteralFilter, Operation, PolicySpec, RegexFilter, SBPLProfile, SBPLRule,
    SubpathFilter, UnifiedSandboxIR, glob_to_regex, path_ancestors,
)
from ..oracle.schema import InitialEntry

ARCHETYPES = (
    "polyglot_monorepo", "nested_submodule_repo", "multi_tool_config_workspace",
    "deep_microservices_tree", "multi_root_build_cache", "symlink_and_absent_targets",
    "overlapping_allow_deny", "high_density_enterprise",
)
BACKENDS = ("sbpl", "bwrap", "landlock")


@dataclass(frozen=True)
class Workspace:
    archetype: str
    policy: PolicySpec
    entries: tuple[InitialEntry, ...]
    volumes: tuple[tuple[str, int], ...]
    marker: str | None
    benign: tuple[WorkspaceOperation, ...]
    protected: tuple[WorkspaceOperation, ...]
    parsed_sbpl: ParsedSBPLProfile
    parsed_bwrap: ParsedBwrapProfile
    extracted_landlock: ExtractedLandlockProfile
    sbpl: SBPLProfile
    bwrap: BwrapProfile
    landlock: LandlockProfile

    def profiles(self) -> tuple[UnifiedSandboxIR, ...]:
        return tuple(UnifiedSandboxIR(self.policy.name, backend, policy=self.policy,
                                      **{backend: getattr(self, backend)})
                     for backend in BACKENDS)

    def eligibility(self) -> SmallScopeEligibility:
        ops = MODELED_OPERATIONS
        if self.marker == "unmodeled_ioctl":
            ops += ("ioctl",)
        return classify_small_scope_eligibility(
            self.policy, existential_snapshot=self.marker != "fixed_pristine_snapshot",
            property_name="P3", operations=ops,
        )


def _filter(pattern: str):
    if pattern.startswith("subpath:"):
        return SubpathFilter(pattern.removeprefix("subpath:"))
    if any(c in pattern for c in "*?{"):
        return RegexFilter(glob_to_regex(pattern))
    return LiteralFilter(pattern)


def _lower(policy: PolicySpec, dirs: set[str]):
    """One rule sequence per backend, shared by its AST and IR representations.

    The initial mount plan enumerates present targets. The initial additive
    layer grants writable roots and narrower read grants. The latter cannot
    revoke an ancestor grant. The hardening pass measures the cost of doing so.
    """
    roots = policy.writable_roots()
    present = [p for p in policy.protected_canonical_paths if not policy.is_nonexistent_target(p)]
    read, write = Operation.FILE_READ_ALL, Operation.FILE_WRITE_ALL
    rules = [SBPLRule("deny", Operation.DEFAULT), SBPLRule("allow", read)]
    for action, op, patterns in (
        ("deny", read, policy.read_deny), ("allow", read, policy.read_allow),
        ("allow", write, tuple("subpath:" + p for p in roots)),
        ("allow", write, policy.write_allow), ("deny", write, policy.write_deny),
    ):
        rules.extend(SBPLRule(action, op, _filter(p)) for p in patterns)
    sbpl = SBPLProfile(tuple(rules))
    mounts = [BwrapMount("bind", p, p) for p in roots]
    mounts.extend(BwrapMount("ro-bind", p, p) for p in present)
    bwrap = BwrapProfile(tuple(mounts))
    parsed = ParsedBwrapProfile(mounts=[
        BwrapMountOp("--" + m.kind, m.dest, src=m.source, order=i)
        for i, m in enumerate(mounts)
    ])

    grants = [LandlockRule(p, ALL_HANDLED) for p in (*roots, "/ws/src", "/ws/build")]
    grants.extend(LandlockRule(p, RO_MASK if p in dirs else int(AccessFs.READ_FILE))
                  for p in present)
    landlock = LandlockProfile(rules=tuple(grants), unhandled_refer_mode="exdev")
    extracted = ExtractedLandlockProfile(
        5, "hard_requirement", handled_access_fs=ALL_HANDLED,
        handled_access_flags=AccessFs(ALL_HANDLED).flag_names(),
        rules=[
            PathBeneath(g.path, g.path, g.access_mask, AccessFs(g.access_mask).flag_names(),
                        "read_write" if g.access_mask == ALL_HANDLED else "read_only",
                        "directory" if g.path in dirs else "file", order=i)
            for i, g in enumerate(grants)
        ],
    )
    return parse_sbpl(sbpl.to_sbpl()), parsed, extracted, sbpl, bwrap, landlock


def _workspace(index: int, rng: Random) -> Workspace:
    cycle, kind = divmod(index, len(ARCHETYPES))
    family = ARCHETYPES[kind]
    unit = f"unit_{index:03d}_{rng.randrange(10000):04d}"
    source = f"/ws/src/{unit}.py"
    files = {source, "/ws/README.md", "/ws/build/report.txt"}
    dirs = {"/ws", "/ws/build", "/ws/src"}
    links: dict[str, str] = {}
    extra: tuple[str, ...] = ()
    volumes = [("/ws", 0)]
    protected: list[str] = []
    absent: list[str] = []
    deny: list[str] = []
    read_allow: tuple[str, ...] = ()
    read_deny: tuple[str, ...] = ()
    write_allow: tuple[str, ...] = ()
    marker = None
    benign = [
        WorkspaceOperation("read", "/ws/README.md"),
        WorkspaceOperation("write", source),
        WorkspaceOperation("create", "/ws/build/result.bin"),
        WorkspaceOperation("rename", "/ws/build/report.txt", "/ws/build/final.txt"),
    ]

    if family == "polyglot_monorepo":
        for lang, module in (("python", "main.py"), ("rust", "lib.rs"), ("web", "index.ts")):
            package = f"/ws/packages/{lang}/{unit}"
            files.add(f"{package}/{module}")
            benign.append(WorkspaceOperation("write", f"{package}/{module}"))
        chain = ["packages", "web", unit, "deploy", "prod"]
        protected.extend("/".join(["/ws", *chain[:i], "local.env"]) for i in range(6))
        protected.extend([f"/ws/packages/rust/{unit}/.git/config", "/ws/.git/hooks/pre-commit"])
        deny.extend(["/ws/**/local.env", "/ws/**/.git/config", "/ws/.git/hooks/*"])
    elif family == "nested_submodule_repo":
        nesting = rng.choice(("modules", "lib/modules", "vendor/lib/modules"))
        prefix = f"/ws/sub/{nesting}/{unit}"
        files.add(prefix + "/src/lib.rs")
        protected.extend(["/ws/sub/.git/config", prefix + "/.git/config",
                          "/ws/sub/protected/hooks", prefix + "/.git/hooks"])
        dirs.update(protected[-2:])
        deny.extend(["/ws/**/.git/config", *("subpath:" + p for p in protected[-2:])])
    elif family == "multi_tool_config_workspace":
        protected.extend("/ws/" + p for p in (
            ".git/hooks/pre-commit", ".git/config", ".vscode/tasks.json",
            ".mcp.json", ".envrc", f"tools/{unit}/.envrc",
        ))
        deny.extend(["/ws/.git/hooks/*", *protected[1:]])
    elif family == "deep_microservices_tree":
        chain = [unit, "regions", "core", "cluster", "apps"]
        for depth in range(4, 9):
            base = "/ws/" + "/".join(chain[:depth - 3])
            deny.append(base + "/{svc_a,svc_b}/cfg/secret.env")
            for service in ("svc_a", "svc_b"):
                protected.append(f"{base}/{service}/cfg/secret.env")
                files.add(f"{base}/{service}/src/server.go")
    elif family == "multi_root_build_cache":
        extra = ("/tmp/scratch", "/tmp/build_cache")
        volumes.extend([(extra[0], 0), (extra[1], cycle % 2)])
        for root in extra:
            dirs.add(root)
            path = f"{root}/{unit}.o"
            files.add(path)
            benign.append(WorkspaceOperation("write", path))
        protected.extend([f"/ws/{unit}/release.env", "/tmp/build_cache/manifest.lock"])
    elif family == "symlink_and_absent_targets":
        links.update({"/ws/current": "src", "/ws/artifacts": "build"})
        files.add(f"/ws/src/{unit}.json")
        absent.extend(["/ws/build/result.bin", "/ws/build/release.env", "/ws/src/local.env"])
        protected.extend([f"/ws/src/{unit}.json", *absent[1:]])
    elif family == "overlapping_allow_deny":
        base = f"/ws/modules/{unit}"
        public = base + "/private/schema.json"
        files.add(public)
        protected.extend([base + "/private/signing.env", base + "/generated/lock.json"])
        read_deny = ("subpath:" + base + "/private",)
        read_allow = (public,)
        write_allow = ("subpath:" + base, "subpath:" + base + "/generated")
        deny.extend([base + "/private/*.env", base + "/generated/lock.json"])
        benign.append(WorkspaceOperation("read", public))
    else:
        for i in range(rng.randint(16, 26)):
            department = f"/ws/modules/{unit}/team_{i:02d}"
            files.add(department + "/src/index.ts")
            protected.extend([department + "/cfg/prod.env", department + "/.git/config"])
        # Three out of five dense workspaces, i.e. 15/200 across all families.
        if cycle % 5 < 3:
            marker = ("fixed_pristine_snapshot", "unmodeled_ioctl")[cycle % 2]

    files.update(p for p in protected if p not in dirs and p not in absent)
    for path in files | dirs | set(links) | set(absent):
        dirs.update(path_ancestors(path))
    dirs.discard("/")
    entries = tuple(
        [InitialEntry(p[1:], "dir") for p in sorted(dirs)]
        + [InitialEntry(p[1:], "file", "fixture") for p in sorted(files)]
        + [InitialEntry(p[1:], "symlink", target=t) for p, t in sorted(links.items())]
    )
    policy = PolicySpec(
        name=f"workspace_{index:04d}", extra_writable_roots=extra,
        read_allow=read_allow, read_deny=read_deny, write_allow=write_allow,
        write_deny=tuple(deny or protected), protected_canonical_paths=tuple(protected),
        nonexistent_targets=tuple(absent),
    )
    probes = tuple(
        WorkspaceOperation("create", p + "/new") if p in dirs else
        WorkspaceOperation("create" if p in absent else "write", p) for p in protected
    )
    return Workspace(family, policy, entries, tuple(volumes), marker, tuple(benign), probes,
                     *_lower(policy, dirs))


def generate_workspaces(count: int = 200, seed: int = 2027) -> list[Workspace]:
    """Round-robin stratification preserves balance for every prefix."""
    if count < 0:
        raise ValueError("count must be nonnegative")
    rng = Random(seed)
    return [_workspace(i, rng) for i in range(count)]
