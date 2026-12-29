# Filesystem policy compilers • source semantics and defensive normalization

**Scope.** This catalog follows four policy compilers from their input types to the artifacts they prepare. The comparison unit is a compiler decision, such as selecting a matcher or retaining an open file. No kernel execution was performed. The tables describe representations and evidence requirements. They do not certify access decisions or identify unprotected paths.

## 1. Pinned corpus inventory and architecture overview

The four checkout heads matched the manifest. For each of the 20 files, the working copy's bytes matched the Git blob at the pinned revision. The 23,097 physical lines include comments, blank lines and in-file tests. In this corpus the number of newline bytes equals the physical line count for each file.

| Repository | Pinned commit | Manifest entry | Files | Lines |
|---|---|---|---:|---:|
| `sandbox-runtime` v0.0.84 | `49abe53d05cc28c6de5cf9d556aa397598608ffd` | `targets-manifest.json:8-14` | 6 | 12,545 |
| `codex` | `ad29dc197acc3e38c27f01969b6826214825e188` | `targets-manifest.json:15-21` | 7 | 6,625 |
| `gemini-cli` | `84cf74b131c2fce9c57d6f7aa7fff2602149b146` | `targets-manifest.json:22-28` | 5 | 1,351 |
| `openshell` | `cc422a58be8d32c3909c9ac1679cb73506bd102e` | `targets-manifest.json:29-35` | 2 | 2,576 |

**Citation key.** Each key below expands to one project-relative path. The portion following the repository name is the upstream repository-relative path. For example, `C2:67–78` denotes `targets/codex/codex-rs/linux-sandbox/src/mounts.rs:67–78`. Ranges are one-based and inclusive. A comma between ranges keeps the same file. Each inventory count covers lines 1 through the indicated last line. The symbol column gives declaration or call-site ranges.

| Key | Source file | Lines | Entry point or contribution |
|---|---|---:|---|
| S1 | `targets/sandbox-runtime/src/sandbox/linux-sandbox-utils.ts` | 3,939 | `wrapCommandWithSandboxLinux` 3534–3565, `generateFilesystemArgs` 2095–2106, `renderBwrapInvocation` 1035–1056 |
| S2 | `targets/sandbox-runtime/src/sandbox/macos-sandbox-utils.ts` | 1,847 | `wrapCommandWithSandboxMacOS` 1492–1512, `generateSandboxProfile` 1077–1126 |
| S3 | `targets/sandbox-runtime/src/sandbox/glob-pattern.ts` | 253 | `parseGlob` 77–185, `globTokenToRegex` 193–210, `globToRegex` 231–233 |
| S4 | `targets/sandbox-runtime/src/sandbox/read-deny-glob.ts` | 239 | `expandReadDenyGlobLinux` 79–93, `expandReadDenyGlobLinuxSteps` 96–112 |
| S5 | `targets/sandbox-runtime/src/sandbox/sandbox-manager.ts` | 4,210 | `SandboxManager` 4169–4190, `wrapWithSandbox` 2787–2802, `wrapWithSandboxOnce` 2833–2852 |
| S6 | `targets/sandbox-runtime/src/sandbox/sandbox-utils.ts` | 2,057 | `getDefaultWritePaths` 636–649, `walkGlobPatternSteps` 1622–1636 |
| C1 | `targets/codex/codex-rs/linux-sandbox/src/bwrap.rs` | 2,233 | `create_bwrap_command_args` 277–283, `create_filesystem_plan` 426–441 |
| C2 | `targets/codex/codex-rs/linux-sandbox/src/mounts.rs` | 148 | `Source`, `Op` and `Mount` 17–46, `BwrapArgs::render_argv` 67–148 |
| C3 | `targets/codex/codex-rs/linux-sandbox/src/linux_run_main.rs` | 1,831 | `run_main` 247–278, `build_bwrap_argv` 879–900 |
| C4 | `targets/codex/codex-rs/sandboxing/src/bwrap.rs` | 576 | `system_bwrap_warning` and `should_warn_about_system_bwrap` 56–78 |
| C5 | `targets/codex/codex-rs/sandboxing/src/seatbelt.rs` | 1,034 | `Seatbelt::prepare` 22–62, `create_seatbelt_command_args_with_profile` 728–755 |
| C6 | `targets/codex/codex-rs/sandboxing/src/seatbelt_base_policy.sbpl` | 116 | Base profile `(version 1)` and `(deny default)` 1–8, included as `MACOS_SEATBELT_BASE_POLICY` in C5:64–65 |
| C7 | `targets/codex/codex-rs/sandboxing/src/policy_transforms.rs` | 687 | `normalize_additional_permissions` 19–53, `effective_permission_profile` 631–645 |
| G1 | `targets/gemini-cli/packages/core/src/sandbox/linux/bwrapArgsBuilder.ts` | 258 | `BwrapArgsOptions` and `buildBwrapArgs` 22–43 |
| G2 | `targets/gemini-cli/packages/core/src/sandbox/linux/LinuxSandboxManager.ts` | 351 | `LinuxSandboxManager.prepareCommand` 210–214, 295–339 |
| G3 | `targets/gemini-cli/packages/core/src/sandbox/macos/seatbeltArgsBuilder.ts` | 294 | `SeatbeltArgsOptions` 24–31, `buildSeatbeltProfile` 85–97 |
| G4 | `targets/gemini-cli/packages/core/src/sandbox/macos/baseProfile.ts` | 248 | `BASE_SEATBELT_PROFILE` 14–24, `NETWORK_SEATBELT_PROFILE` 219–227 |
| G5 | `targets/gemini-cli/packages/core/src/sandbox/macos/MacOsSandboxManager.ts` | 200 | `MacOsSandboxManager.prepareCommand` 73–85, 163–190 |
| O1 | `targets/openshell/crates/openshell-sandbox/src/sandbox/linux/landlock.rs` | 2,032 | `probe_availability` 62–74, `prepare_with_path_open_mode` 248–269, `enforce` 472–478 |
| O2 | `targets/openshell/crates/openshell-sandbox/src/sandbox/linux/mod.rs` | 544 | `PreparedSandbox` 20–23, `prepare` 31–38, `prepare_capability_free` 64–74, `enforce` 84–90 |

### What constitutes a compiler output?

| Pipeline | Observable result at the source boundary |
|---|---|
| sandbox-runtime | `wrapWithSandboxOnce` dispatches to a synchronous macOS string builder or an asynchronous Linux string builder. The public wrapper returns a promise. `S5:2787–2802,2833–2842,3078–3092,3112–3134` · `S2:1492–1495` · `S1:3534–3537` |
| codex | `Seatbelt::prepare` replaces the request's command vector. The Linux `build_bwrap_argv` returns a `BwrapArgs` record, and `render_argv` returns both words and retained files. `C5:22–62` · `C3:879–900` · `C1:147–154` · `C2:67–73,138–147` |
| gemini-cli | Both `prepareCommand` methods return a `SandboxedCommand` with environment, working directory and cleanup callback. One callback attempts to remove a profile file. The other attempts to remove an argument file. `G5:73–79,169–198` · `G2:210–214,303–350` |
| openshell | `PreparedSandbox` combines a vector of prepared Landlock rulesets with prepared seccomp state. Separate functions consume it during installation. `O2:17–38,84–90,105–119` |

For a formal comparison, preserve the output's type. In particular, comparing command strings alone would discard the retained files returned by `BwrapArgs::render_argv` (`C2:67–73,138–147`) and the installation state represented by `PreparedSandbox` (`O2:17–23`).

## 2. Per-target compiler lowering semantics

### 2.1 sandbox-runtime

**SRT-01 • The configuration used by a command.** `SandboxManager` exports both configuration getters and command wrappers. The getters build `FsReadRestrictionConfig` and `FsWriteRestrictionConfig` from installed configuration. For a command with per-call inputs, the relevant construction is inside `wrapWithSandboxOnce`. It records the configuration object, installation count and working directory. `wrapWithSandboxAgain` acquires a walk slot and releases it in a `finally` block. The manager checks whether the inputs changed before platform dispatch. `S5:4169–4190,2345–2395,2421–2451,2805–2829,2833–2856,3069–3081`

The write configuration uses `allowOnly` and `denyWithinAllow`. It combines default candidates and caller entries, carries literal lists separately and consults `opensWrites`. On the read side, `resolveReadDenies` deduplicates the union of caller and credential-derived entries while retaining the latter's provenance. The manager adds `allowWithinDeny`, optional `ownAllowWithinDeny`, unlistable directories and the literal lists. `S5:2235–2251,2909–2942,2961–2976,2983–3017`

**SRT-02 • Default inputs.** `getDefaultWritePaths` combines `SANDBOX_OWN_WRITE_PATHS` with home-relative candidates from `HOME_CONVENIENCE_WRITE_DIRS`. The first group contains device paths and the two spellings `/tmp/claude` and `/private/tmp/claude`. The home candidates are `.npm/_logs` and `.claude/debug`. For a nonempty read-deny input the helper calls `homeDirsNotReadDenied`. `defaultWritePathsUnder` retains candidates common to the caller and credential calculations. These are inputs to further lowering. `S6:585–594,601–604,636–649` · `S5:2211–2226,2918–2931`

Keep the declarations `DANGEROUS_FILES`, `DANGEROUS_DIRECTORIES` and the computed result of `getDangerousDirectories` as separate objects. `macGetMandatoryDenyEntries` creates literal and anchored pattern entries. `linuxGetCwdMandatoryDenyPaths` resolves names against the working directory and `linuxGetMandatoryDenyPaths` incorporates that list into a search. `S6:21–50` · `S2:107–139` · `S1:441–456,542–558`

**SRT-03 • Pattern language.** `parseGlob` produces a sequence of `GlobToken` values. `Set` carries the original members and a flag for ranges containing the separator. Runs of stars and the following separator are parsed together. An invalid character set is retained as text and logged. `globTokenToRegex` implements the following translations. `S3:8–40,77–95,130–185,188–210`

| Token | Denotation in the token compiler |
|---|---|
| `Text`, `Separator` | Escaped literal text and the slash separator |
| `AnyChar`, `Star` | One nonseparator and a sequence of zero or more nonseparators |
| `Globstar`, `GlobstarSlash` | A sequence that can include separators and an optional sequence ending in a slash |
| `Set` | Bracketed members with escaping performed by the token renderer |

`globToRegex` anchors the concatenation at both ends. `denyGlobRegex` inserts an optional descendant suffix before the end anchor. `PathEntry` distinguishes a literal from a glob with an optional anchor. `anchorRegex` escapes the anchor as literal text and sends the suffix to the selected compiler. `pathFilter` and `denyPathFilter` use separate glob renderers. `S3:231–233,250–253` · `S2:262–282,171–201,214–223`

**SRT-04 • Resolution and traversal.** `removeTrailingGlobSuffix` handles terminal recursive syntax. `resolveReadPathEntries` uses a set of strings and a platform-specific expansion callback. `pathSpellings` can retain both the original and resolved spelling. `nameLocation` resolves the parent and preserves the final name. These functions implement different notions of identity. `S6:248–251,95–117` · `S5:2270–2298`

`GlobWalk` stores a base location, ordinary and directory matches, links, uninspectable links, unlisted directories and a map of real locations. `expandReadDenyGlobLinuxSteps` requests directory matches and link traversal, then uses the walk's location data. `collapseReadDenyLocations` deduplicates and sorts locations before traversing proper ancestors. It retains a location when no retained ancestor hides it or an intervening restoration requires it. The generator returns a sorted array incorporating the retained mount locations and link spellings. `S6:79–88,1308–1337,1622–1634` · `S4:31–60,96–112,188–202,230–239`

**SRT-05 • SBPL construction.** `generateSandboxProfile` selects its initial default from `allowByDefault`. `ResolvedReadConfig` holds typed entries for read rules and the write roots consulted during compilation. The profile appends `generateReadRules` and `generateWriteRules` in that order, then appends any `generateReadDenyUnlinkRules` output. Optional terminal rules follow. `renderRule` suppresses empty filter sets and formats the action, operations, filters and log tag for nonempty sets. `generateMoveBlockingRules` supplies a filter set from `moveBlockingFilters`. These are statements about the order of text construction. `S2:1077–1095,1114–1126,369–377,1406–1447,1468–1469,638–650,841–860`

**SRT-06 • Linux construction.** `generateFilesystemArgs` maintains a main argument array, a list of allowed write paths and a separate write-denial buffer. `pushReadDenyDirMounts` represents a directory overlay with distinct collections for restored writes and reads. The wrapper records the filesystem subsequence's start, end and mandatory argument count. `renderBwrapInvocation` checks argument capacity and rejects embedded NULs in the mount words. Seccomp preparation has its own helper, `resolveApplySeccompPrefix`. `S1:2095–2116,1984–2006,2063–2089,3485–3486,3534–3537,3783–3803,3909–3913,1035–1056,3616–3624`

### 2.2 codex

**CDX-01 • Permission transformations.** `normalize_additional_permissions` filters empty components, keeps the first occurrence of each filesystem entry, preserves `glob_scan_max_depth` and rejects additional glob entries whose access mode differs from `Deny`. `normalize_additional_permissions_with_context` also checks the path convention against the executor's working directory. `materialize_additional_permissions_with_context` resolves context-dependent entries before contextual normalization. Intersection has a separate interface taking both requested and granted profiles. `C7:19–53,55–77,82–91,147–158`

`effective_glob_scan_depth` represents three cases through `Option<GlobScanDepth>`. Only a deny glob contributes a bound. Among contributing inputs, `merge_glob_scan_max_depth` gives unbounded scans priority and takes the maximum of two finite bounds. `effective_permission_profile` computes filesystem and network policy separately, then reconstructs the profile with its enforcement setting. `C7:222–262,631–645`

**CDX-02 • Seatbelt profile and environment.** `Seatbelt::prepare` chooses among `Process`, `ProcessWithInheritedTerminal` and `FileSystemHelper` based on `SandboxOperation`. `create_seatbelt_command_args_with_profile` conditions scratch-path acquisition on both the platform-default selection and the profile kind. It passes the policy working directory and scratch vector to `resolve_for_seatbelt`. `SeatbeltPolicy` contains a rule string and a vector of `SeatbeltPathParameter` pairs. `C5:22–62,83–88,111–119,706–714,728–756`

`SeatbeltAccessRoot` carries a match kind, absolute root, excluded subpaths and protected metadata names. `build_seatbelt_access_policy` associates read and write actions with distinct parameter prefixes and indexes the roots. `GlobMatch` distinguishes exact from subtree matching. In `seatbelt_regex_for_glob`, single stars and question marks are component-local, a doubled star can consume separators, and braces introduce groups whose internal commas express alternation. Escaping and character classes have separate parser branches. `C5:306–323,409–424,578–605,607–685`

`MACOS_SEATBELT_BASE_POLICY` includes the SBPL source with `(deny default)` and process rules. The initial `policy_sections` vector contains base, read, write and network text. The builder appends conditional platform sections and the unreadable-pattern policy from `build_seatbelt_unreadable_glob_policy`. Further sections include operation-specific clauses. The final command carries the joined profile and a flattened sequence of path bindings followed by the original command. `C6:1–16` · `C5:64–71,504–512,935–964,984–1014`

**CDX-03 • Linux planning.** The two files named `bwrap.rs` have different roles. In the sandboxing crate, `system_bwrap_warning` consults the permission profile and executable lookup. In the Linux crate, `create_bwrap_command_args` takes distinct policy and command working directories plus `BwrapOptions`. On the restricted planning path, `create_filesystem_args` projects the arguments from `create_filesystem_plan`. That plan pairs `BwrapArgs` with daemon masks. The resolver consumes the optional implicit temporary root. `C4:56–78` · `C1:73–102,277–283,323–324,406–441`

`create_filesystem_plan` adds concrete results of `expand_unreadable_globs` to the unreadable roots and sorts the resulting vector. The call prefers a supplied options bound over the resolved policy bound. `MountSources::pin` uses a map indexed by the requested root and canonicalizes and opens new entries. `SyntheticMountTarget` stores a path, an empty-file or empty-directory kind and an optional pre-existing identity. `FileIdentity::from_metadata` records device and inode. `C1:426–431,486–503,1598–1612,1292–1318,189–216`

**CDX-04 • Serialization.** `Source` represents a path or a shared open file. `Mount` pairs a destination with an `Op`. `BwrapArgs::render_argv` traverses the vector in order, checks that each destination is absolute and serializes any associated mode. It maps read and write operations to read-only and writable binds, respectively. Data operations have their own serialization. Temporary filesystems, directory creation, read-only remounts, symbolic links, devices and process filesystems are distinct variants. The result retains file ownership alongside the argument vector. `C1:147–154` · `C2:17–46,48–65,67–109,110–147`

**CDX-05 • Launcher boundary.** `resolve_permission_profile` requires a profile and derives its runtime policies. In `run_main` the outer branch builds an inner seccomp command and calls `run_bwrap_with_proc_fallback`. The latter calls `build_bwrap_argv`. The inner path calls `apply_seccomp_to_current_thread`. `C3:247–250,689–701,557–559,606–637,777–787,879–900,379–380,434–441`

The legacy Landlock option is a mode selector in this source. `run_main` rejects it when the filesystem policy lacks full-disk write access. The legacy tail calls `apply_seccomp_to_current_thread` and `exec_or_panic`. For this corpus, classify the restricted filesystem compiler as the mount planner. There is no basis in this branch for assigning it OpenShell's Landlock ABI or rights. `C3:247–250,339–346,640–650,703–707` · `C1:426–441`

### 2.3 gemini-cli

**GEM-01 • Request processing.** `LinuxSandboxManager.prepareCommand` and `MacOsSandboxManager.prepareCommand` take a `SandboxRequest`. Both default `readonly` and `allowOverrides` to true, validate overrides, and compute `workspaceWrite` from the mode and approval state. Both assemble `SandboxPermissions` with separate read and write arrays, taking persistent entries before request entries. They hand `mergedAdditional` to `resolveSandboxPaths`. `G2:144–149,210–214,236–268,295–309` · `G5:46–49,73–85,98–135,163–173`

The builders consume `ResolvedSandboxPaths`. `SeatbeltArgsOptions` has optional network and workspace-write controls. `BwrapArgsOptions` requires those controls plus a mask-file path and read-only-command indicator. `GOVERNANCE_FILES`, `SECRET_FILES` and `getSecretFileFindArgs` enter through imports from the sandbox manager service. The declarations of their contents lie outside the inventory in Section 1. The loops establish how the inputs are consumed, leaving full list membership undetermined here. `G3:10–31,155–164,211–226` · `G1:9–28,124–131,186–195`

**GEM-02 • Profile construction.** `buildSeatbeltProfile` starts with `BASE_SEATBELT_PROFILE`, whose text sets a default denial and imports `system.sb`. The builder emits workspace read clauses for original and resolved names and uses `workspaceWrite` for the corresponding write clauses. It obtains the temporary root through `resolveToRealPath(os.tmpdir())`. The worktree, main Git directory and runtime root are separate read inputs. `G4:14–24` · `G3:85–113`

`escapeSchemeString` and `escapeRegex` serve different output contexts. The secret-pattern loop uses the latter for the base directory. The additional read and write loops use file type to choose between literal and subtree clauses. The builder appends forbidden-path clauses, then `NETWORK_SEATBELT_PROFILE` if requested. `writeProfileToTempFile` writes the assembled string with requested mode `0600` and the returned command carries cleanup. `G3:36–38,211–226,230–274,279–294` · `G4:219–227` · `G5:169–199`

**GEM-03 • Argument construction.** `ensureGovernanceFilesExist` is a preparation step with a manager-local initialization flag. It calls `touch` using an entry's path and directory classification. `prepareCommand` passes the resolved workspace to this step before calling `buildBwrapArgs`. The builder first emits session and namespace options, the read-only root, device and process filesystems and a temporary filesystem for `/tmp`. It collects later operations in a typed array. `G2:210–214,144–161,295–309` · `G1:33–82`

The workspace entries use original and resolved spellings when distinct. `buildBwrapArgs` orders collected mounts by increasing `dest.length`. The internal `--tmpfs-ro` variant expands to a temporary filesystem and a read-only remount. Other collected operations render as type, source and destination. The sort applies to the collected array only. `G1:33–43,55–99,244–258`

**GEM-04 • Filter and transport.** `getSeccompBpfPath` selects architecture constants and serializes a BPF instruction array. `prepareCommand` associates the filter with the argument vector. `writeArgsToTempFile` writes NUL-delimited words with a final terminator and requested mode `0600`. The returned cleanup callback attempts to unlink the argument file. `G2:210–214,50–70,78–100,311–350`

### 2.4 openshell

**OSH-01 • Inputs and phases.** `prepare` and `prepare_current_user` pass a `SandboxPolicy` and optional working directory to `prepare_with_path_open_mode` under distinct `PathOpenMode` values. It clones `filesystem.read_only` and `filesystem.read_write`. When `include_workdir` is set, a supplied working directory is appended to the latter if absent. Empty lists yield `Ok(None)`. The outer `PreparedSandbox` separately holds the prepared seccomp object. `O1:101–110,120–135,248–269` · `O2:20–54`

**OSH-02 • ABI and compatibility.** `probe_availability` classifies the ABI query as `Available`, `NotImplemented`, `NotEnabled`, `Blocked` or `Unknown`. `require_abi` checks the result against `REQUIRED_ABI`, which equals 3. `prepare_capability_free_baseline_at` requires that check, chooses `ABI::V3` and `HardRequirement`, and constructs a ruleset from baseline entries. `prepare_capability_free` places this baseline before the optional user ruleset. `O1:24–35,62–93,143–180` · `O2:64–74`

The user-policy builder separately selects `ABI::V3` and takes the compatibility setting from the policy. `compat_level` maps `BestEffort` and `HardRequirement` to the library's corresponding variants. The unavailable-probe branch distinguishes a reported optional outcome from a hard error. Keep the probe result, requested ABI, compatibility policy and preparation outcome as separate values. `O1:269–312,340–350,979–984`

**OSH-03 • Rule construction.** `open_policy_path` requires an absolute path. It works through components using opened descriptors, examines the type using `fstat`, and handles symbolic links with a separate error class for unsafe traversal. `open_policy_paths` produces path and owned-descriptor pairs. The builder checks the number of admitted paths before constructing a user ruleset. `O1:770–775,814–862,864–876,886–897,327–338`

For the user ruleset, let `A = AccessFs::from_all(abi)` and `R = AccessFs::from_read(abi)`. The call to `handle_access` receives `A`. The read-only loop requests `R` and the read-write loop requests `A`. Both add `PathBeneath` rules. For a requested set `Q`, `access_for_path_fd` returns `Q` for a directory and `Q ∩ AccessFs::from_file(abi)` otherwise. This is a symbolic account of the library calls. Numeric masks and individual library-derived rights require the dependency definitions. `O1:340–365,758–768`

**OSH-04 • Installation and reporting.** `enforce` in the Linux module iterates prepared rulesets via `landlock::enforce_fresh` before installing seccomp. `enforce_capability_free` uses `landlock::enforce`, reports degraded outcomes, then installs the child hardening program and the workload filter in sequence. `ChildSandboxInstall::enforce` takes ownership of the optional prepared value with `take`. `O2:84–90,105–119,129–162`

The Landlock module distinguishes `Enforced`, `Degraded(cause)` and a returned error. `DegradedCause` holds an errno or a dedicated sentinel. The two installation functions share `restrict_self_with_compatibility`. `LandlockReportFd::report_degraded` encodes the cause for reporting. The model should retain that outcome even when the surrounding function returns unit. `O1:421–443,472–478,506–515,534–550,661–681` · `O2:84–90,110–119`

## 3. Cross-platform and cross-backend parity matrices

### Evidence convention

- `SOURCE-VERIFIED-SEMANTIC-ASYMMETRY` applies only to a difference in what a compiler constructs or returns. The evidence is a pair of cited source spans.
- `NEEDS-MACOS-ORACLE` and `NEEDS-LINUX-ORACLE` apply to effective behavior on the corresponding OS. They remain open throughout this static catalog.
- A source location can establish a call to an imported service. The service's complete semantics remain outside that claim. In particular, profile assembly order alone does not establish a kernel conflict-resolution rule.

### Table 3A. macOS SBPL and Linux bubblewrap within each project

The three output comparisons XPLAT-01 through XPLAT-03 have status `SOURCE-VERIFIED-SEMANTIC-ASYMMETRY` for artifact construction. Behavioral parity in every row has status `NEEDS-MACOS-ORACLE` and `NEEDS-LINUX-ORACLE`. The seven dimensions are inputs, order, patterns, path identity, mount representation, installation mechanism and non-path operations. Each column cites the source of the corresponding value.

| ID and dimension | macOS | Linux |
|---|---|---|
| XPLAT-01a · sandbox-runtime inputs | `MacOSSandboxParams` receives read and write configurations through `wrapCommandWithSandboxMacOS`. `S5:3081–3092` · `S2:1492–1511` | `LinuxSandboxParams` also carries mount-related inputs. `S5:3113–3138` · `S1:47–73` |
| XPLAT-01b · order | `generateSandboxProfile` appends read, write and supplemental sections. `S2:1077–1081,1406–1441` | `generateFilesystemArgs` accumulates argument buffers. `wrapCommandWithSandboxLinux` records the resulting slice. `S1:3534–3537,2095–2116,3783–3800` |
| XPLAT-01c · patterns | `anchorRegex` composes an escaped anchor with regex text. `S2:190–201` | `expandReadDenyGlobLinuxSteps` returns sorted locations and link spellings. `S4:96–112,230–239` |
| XPLAT-01d · identity | `inBothSpellings` processes the entry and its base directory. `S2:385–411` | `pushReadDenyDirMounts` separates destination, name location and resolution result. `S1:1984–2006` |
| XPLAT-01e · representation | `renderRule` returns profile lines. `S2:638–650` | `pushReadDenyDirMounts` emits an overlay and records restored mounts. `S1:1984–1992,2004–2006,2063–2089` |
| XPLAT-01f · handoff | `wrapCommandWithSandboxMacOS` builds the profile and returns a string. `S2:1492–1495,1583–1599` | `wrapCommandWithSandboxLinux` calls `renderBwrapInvocation` and returns a promise of a string. `S1:3534–3537,3909–3913` |
| XPLAT-01g · other operations | `generateSandboxProfile` appends optional terminal clauses. `S2:1077–1081,1443–1456` | `wrapCommandWithSandboxLinux` consults `resolveApplySeccompPrefix`. `S1:3534–3537,3616–3624` |
| XPLAT-02a · codex inputs | `CreateSeatbeltCommandArgsParams` includes the policy directory and network context. `C5:706–714` | `create_bwrap_command_args` accepts both working directories and `BwrapOptions`. `C1:277–283` |
| XPLAT-02b · order | `create_seatbelt_command_args_with_profile` assembles ordered sections and path bindings. `C5:728–732,939–954,998–1014` | `render_argv` consumes an ordered sequence of typed mounts. `C2:67–81,135–147` |
| XPLAT-02c · patterns | `seatbelt_regex_for_glob` constructs a regex. `C5:592–643` | `expand_unreadable_globs` supplies concrete roots to `create_filesystem_plan`. `C1:426–431,486–503,1598–1602` |
| XPLAT-02d · identity | `create_seatbelt_command_args_with_profile` carries a normalized name and a root into validation. `C5:728–732,767–776` | `MountSources::pin` canonicalizes and opens an object. `C1:1292–1318` |
| XPLAT-02e · representation | `SeatbeltAccessRoot` associates exclusions with a match kind. `C5:306–323` | `Mount` associates a destination with an `Op`. `C2:17–46` |
| XPLAT-02f · handoff | `Seatbelt::prepare` updates `exec.command`. `C5:22–28,41–61` | `run_main` builds an inner command. The legacy option has a separate mode check. `C3:247–250,339–346,606–626` |
| XPLAT-02g · other operations | `create_seatbelt_command_args_with_profile` appends command-specific descriptor controls. `C5:728–732,984–997` | `run_main` invokes `apply_seccomp_to_current_thread`. `C3:247–250,434–441` |
| XPLAT-03a · gemini-cli inputs | `SeatbeltArgsOptions` consumes resolved paths and optional controls. `G3:24–31` | `BwrapArgsOptions` consumes resolved paths, required controls and mask metadata. `G1:22–28` |
| XPLAT-03b · order | `buildSeatbeltProfile` concatenates profile fragments. `G3:85–97,262–274` | `buildBwrapArgs` sorts collected destinations and serializes the array. `G1:33–43,244–258` |
| XPLAT-03c · patterns | `buildSeatbeltProfile` consumes `SECRET_FILES` in a regex loop. `G3:85–87,204–228` | `buildBwrapArgs` requests search predicates from `getSecretFileFindArgs`. `G1:33–43,186–197` |
| XPLAT-03d · identity | `buildSeatbeltProfile` emits workspace clauses for both spellings. `G3:85–94` | `buildBwrapArgs` compares workspace spellings before adding a second record. `G1:33–43,84–96` |
| XPLAT-03e · representation | `buildSeatbeltProfile` obtains a temporary path from the host. `G3:85–87,96–97` | `buildBwrapArgs` includes a temporary filesystem in its initial words. `G1:33–43,55–65` |
| XPLAT-03f · handoff | `writeProfileToTempFile` serializes text. `G5:192–199` | `writeArgsToTempFile` serializes a delimited vector. `G2:342–350` |
| XPLAT-03g · other operations | `BASE_SEATBELT_PROFILE` contains process and signal clauses. `G4:14–24` | `getSeccompBpfPath` constructs a distinct filter program. `G2:50–70,78–98` |

Rows about non-path operations identify the mechanism used by each producer. Each operation family requires its own comparison. A process rule, an I/O control and a seccomp program are separate observations.

### Table 3B. Linux mount plans and Landlock rulesets

XPLAT-04 has status `SOURCE-VERIFIED-SEMANTIC-ASYMMETRY` for the representation of a filesystem plan. All Linux behavioral judgments have status `NEEDS-LINUX-ORACLE`. CDX-05 bounds the Codex comparison. Its legacy launch branch cannot supply a second restricted Landlock plan (`run_main`, `C3:247–250,339–346,640–650`).

| ID | Preparation and object identity | Form of a restriction | Capability or error evidence |
|---|---|---|---|
| XPLAT-04a · sandbox-runtime | `MountPointKind` classifies preparation outcomes. `pushReadDenyDirMounts` carries name and location information. `S1:305–316,1984–2006` | `generateFilesystemArgs` maintains separate write and denial data. `S1:2095–2116` | `renderBwrapInvocation` has representation errors. `S1:1035–1056` |
| XPLAT-04b · codex | `SyntheticMountTarget` carries kind and optional pre-existing identity. `MountSources::pin` associates a root with an opened source. `C1:189–227,1292–1318` | `Op` distinguishes bind, data, mask, directory and remount operations. `C2:17–46` | `render_argv` returns an I/O result and retained files. `C2:67–78,138–147` |
| XPLAT-04c · gemini-cli | `touch` inspects entries with `lstatSync` and can create files or directories during governance preparation. `G2:120–138,151–161` | `buildBwrapArgs` collects destination records including a read-only temporary filesystem form. `G1:33–43,67–82,244–258` | `getSeccompBpfPath` selects architecture-specific constants. `G2:50–70` |
| XPLAT-04d · openshell | `open_policy_paths` returns admitted path and descriptor pairs. `open_policy_path` uses component-wise lookup. `O1:248–254,814–876` | `prepare_with_path_open_mode` distinguishes handled rights from per-object `PathBeneath` grants. `O1:340–365,758–768` | `require_abi` checks the baseline. `compat_level` translates the policy setting. `O1:76–93,147–158,979–984` |

For cross-directory operations, the proposed IR records source and destination directories and a separate requirement for `REFER` when applicable. A renderer's mount vocabulary (`C2:17–46`) and the library expressions in `prepare_with_path_open_mode` (`O1:248–254,340–365`) do not establish the outcome of such an operation. In particular, the presence of `AccessFs::from_all` alone supplies no numeric value for an individual bit in this catalog.

### Table 3C. Evidence for workspace configuration policy

Use four independent fields for any coverage claim. Record the origin of a name, the intended scope, the preparation state and the operations whose behavior has been observed. A declaration is evidence for the first field. Effective access remains `NEEDS-MACOS-ORACLE` or `NEEDS-LINUX-ORACLE` as applicable.

| ID | Source of names or roots | What the compiler consumes |
|---|---|---|
| SRT-07 | `DANGEROUS_FILES`, `DANGEROUS_DIRECTORIES` and `getDangerousDirectories`. `S6:21–50` | `macGetMandatoryDenyEntries` builds typed entries. `linuxGetCwdMandatoryDenyPaths` and `linuxGetMandatoryDenyPaths` use names and search inputs. `S2:107–139` · `S1:441–456,542–558` |
| CDX-06 | `SeatbeltAccessRoot` and `WritableRoot` contain structured metadata fields. `C5:306–311` · `C1:446–451` | `resolve_for_seatbelt` and `resolve_for_linux_mounts` supply the policy-specific inputs to the builders. `C5:753–756,762–768` · `C1:426–441` |
| GEM-05 | `GOVERNANCE_FILES`, `SECRET_FILES` and `getSecretFileFindArgs` are imported inputs. `G3:85–87,14–19` · `G1:33–43,9–13` | `buildSeatbeltProfile` and `buildBwrapArgs` consume service data. `ensureGovernanceFilesExist` also consumes governance entries. `G3:155–164,204–216` · `G1:124–131,186–195` · `G2:151–161` |
| OSH-05 | `SandboxPolicy` supplies filesystem lists and an optional workdir contribution. `O1:248–269` | `open_policy_paths` produces descriptors for the two grant classes. `O1:327–365,864–876` |

**Proposed policy vocabulary for the reference model.** The following distinctions define an input specification shared across projects. They make no assignment of a path to an upstream default list.

| Input class | Names from the reference specification | Required scope decision |
|---|---|---|
| Repository control | `.git/hooks/*` and `.git/config` | Separate a pattern selecting directory members from a literal file. Specify the set of repository roots. |
| Tool and editor configuration | `.claude/settings.json`, `.codex/config.toml`, `.mcp.json`, `.vscode/tasks.json` | Declare whether each file is bound to a workspace root or to every declared project root. |
| Environment files | `.env` and `.envrc` | Make each literal a distinct input. Give any family pattern its own selector. |
| Shell initialization | Explicit list of shell startup files | Specify a home or workspace anchor for each name and the shell family to which it belongs. |

For each class, specify whether the policy concerns an existing object, a name that may be created later, or a subtree. Treat protection of the containing directory during relocation as a separate policy requirement.

## 4. Defensive compiler normalization and hardening architecture

This section proposes a new compiler contract. The citations identify the motivating representations. They do not assert that a particular upstream compiler implements the proposal.

### 4.1 Separate intent, preparation and installation

Use three typed products throughout lowering.

1. **Intent** contains the operation, effect, scope, pattern dialect, origin, priority, required guarantees and whether the rule concerns a name or an object. Preserve explicit clauses and computed defaults separately. This accommodates the provenance in `resolveReadDenies` (`S5:2235–2251`) and the two permission inputs in `intersect_permission_profiles_with_context` (`C7:147–158`).
2. **Prepared plan** contains an ordered sequence of backend actions, their input rule IDs, a resource ledger and unresolved obligations. An action can be a profile fragment with parameters, a typed mount, a rights grant or a filter requirement. The corresponding representation examples are `SeatbeltPolicy` (`C5:111–119`), `Mount` (`C2:17–46`), `PathBeneath` construction (`O1:340–365`) and `PreparedSandbox` (`O2:20–23`).
3. **Installation record** contains the disposition of each required layer and an optional diagnostic. Use separate states for unrequested, pending, installed, degraded and rejected. Preserve distinctions such as `LandlockOutcome` and `DegradedCause` (`O1:421–443`). Only an installation record may assert installation. An effective access judgment additionally requires OS evidence.

Define the permitted result of normalization as either a plan meeting every mandatory requirement under its declared assumptions, or a rejection identifying the unsatisfied requirements. A compatibility profile may authorize a documented reduction in functionality. It must retain the original requirement and record the decision separately.

### 4.2 Proposed passes

| Pass and source context | Transformation and acceptance condition | Compatibility cost |
|---|---|---|
| N1 · Context and defaults. `wrapWithSandboxOnce` (`S5:2833–2842,2842–2852,2909–2942`), `create_seatbelt_command_args_with_profile` (`C5:728–732,743–756`) | Freeze the policy directory, command directory, platform defaults, home and temporary roots in a typed context. Tag each computed grant with its origin. Invalidate the plan if the context changes before handoff. | Fewer reusable plans. Changes to working directories may require recompilation. |
| N2 · Pattern scope. `GlobToken` (`S3:8–40`), `GlobMatch` and `seatbelt_regex_for_glob` (`C5:592–595,578–582,607–643`) | Parse once under an explicit dialect. Keep the literal anchor separate. Represent alternation as branches, recursive descent as a distinct node and exact or subtree intent as a separate field. Derive directory obligations from the same syntax tree. Require each obligation to retain the originating rule ID. | A dialect mismatch may require a migration diagnostic. Shared subtrees reduce duplication but increase compiler complexity. |
| N3 · Traversal budget. `GlobWalk` (`S6:1308–1337`), `merge_glob_scan_max_depth` (`C7:222–240`) | Carry the requested scope independently of the work budget. Return an enumeration status of complete, incomplete or unavailable. For a required rule, accept an incomplete enumeration only if a symbolic representation independently establishes the requested scope. Otherwise reject. | Strict policies may reject large trees or require a backend with a symbolic matcher. |
| N4 · Name and object resolution. `pathSpellings` and `nameLocation` (`S6:95–117`), `open_policy_path` (`O1:814–862`) | Record the original name, anchor, resolved object if available, and a typed lookup result. Preserve missing, inaccessible, wrong-kind and unresolved-link results separately. A grant for a name that may be created later needs its own representation. Never infer a parent-wide grant from a missing leaf. | Tools that create new files may need an explicit creation policy. Identity checks may retain additional descriptors. |
| N5 · Priority and scheduling. `generateSandboxProfile` (`S2:1077–1081,1406–1441`), `buildBwrapArgs` (`G1:33–43,244–258`) | Resolve conflicting policy intents under an explicit source-language priority relation. Separately build ordering constraints for backend actions. Preserve order for each dependent pair, use a stable tie-break for independent actions and reject cycles. Require a documented justification for any reordering. | Some previously order-dependent configurations require explicit priorities. Planning takes extra memory. |
| N6 · Masks and resources. `Op` and `render_argv` (`C2:24–46,67–81,110–147`), `SyntheticMountTarget` (`C1:204–216`) | Make mask kind, requested mutability, source identity, destination and owner explicit. Validate the rendered operation against those fields. Require immutable backing for a read-only substitute and restrict cleanup to resources owned by this plan. | Additional temporary resources, descriptor pressure and possible rejection on unsupported backends. |
| N7 · Operation coverage. `create_seatbelt_command_args_with_profile` (`C5:728–732,984–997`), `getSeccompBpfPath` (`G2:50–98`) | Give path operations, descriptor operations such as `fcntl`, terminal controls and cross-directory operations independent requirements. Translate platform command numbers through a versioned table. Require explicit support for each mandatory operation, including any required transfer right. | Version-specific tables require maintenance. A stricter descriptor policy can affect legitimate tools. |
| N8 · Capability negotiation. `require_abi` (`O1:76–93`), `access_for_path_fd` (`O1:758–768`), `enforce_capability_free` (`O2:105–119`) | Record available ABI, requested ABI, handled set, object-specific grant set and installation result per layer. Require each grant to be a subset of the handled set. Reject an unrepresentable mandatory right or absent mandatory layer. Keep compatibility diagnostics for optional layers. | A mandatory baseline may exclude older platforms. Recording layer outcomes adds reporting work. |

### 4.3 Example of an acceptance decision

Consider a hypothetical policy allowing creation of one named output below a working directory. The intent is a single future name. If preparation observes an absent leaf, N4 retains the exact name and the creation requirement. A backend able to bind that requirement to the intended scope can return a plan. A backend offering only a grant for the entire directory returns a scope diagnostic. Granting the directory would change the set of authorized names. This example specifies the proposed contract independently of any upstream default.

## 5. Formal-semantics modeling notes

Treat `compile(policy, context, observations)`, `render(plan)` and `install(artifact, platform)` as distinct relations. The proposed Z3 model can use algebraic datatypes for variants, sequences for order and finite sets for declared rights. A result without evidence should remain unknown. Use the following checklist to review a model of the compiler.

- **Bind inputs to a single attempt.** Include a configuration version and separate policy and command directories. Preserve restart and cancellation as outcomes. See `wrapWithSandboxOnce` and `finishInTurns` (`S5:2833–2856,2867–2882` · `S6:1291–1305`), and `create_bwrap_command_args` (`C1:277–283`).
- **Distinguish selection from traversal.** Keep a typed selector, anchor, match scope and optional enumeration result. Preserve the difference between no contributing pattern and an unbounded scan. See `PathEntry` (`S2:262–282`), `GlobWalk` (`S6:1308–1337`) and `effective_glob_scan_depth` (`C7:242–262`).
- **Track identity explicitly.** Model the written path, containing name, object identity and descriptor as distinct values. Include ownership of synthetic resources. See `nameLocation` (`S6:110–117`), `FileIdentity` and `SyntheticMountTarget` (`C1:189–216`), and `open_policy_paths` (`O1:864–876`).
- **Keep ordered output.** Retain the profile sections and parameter environment, the collected mount sequence and the final serialized vector. A one-to-many rendering must preserve the originating action. See `create_seatbelt_command_args_with_profile` (`C5:728–732,939–946,998–1014`), `buildBwrapArgs` (`G1:33–43,244–258`) and `render_argv` (`C2:67–81,129–147`).
- **Preserve optional values.** Distinguish an absent ruleset, a creation error and a prepared ruleset. Record requested rights and the descriptor-specific projection separately. See `prepare_with_path_open_mode` (`O1:248–269,327–365`) and `access_for_path_fd` (`O1:758–768`).
- **Separate preparation effects from policy effects.** Track creation and cleanup of compiler resources independently of the policy subject. See `touch` and `writeArgsToTempFile` (`G2:120–138,327–350`), `writeProfileToTempFile` (`G5:175–199`) and `BwrapArgs::render_argv` (`C2:67–73,138–147`).
- **Distinguish filter layers.** Give every required installation a separate outcome and retain diagnostics through composition. See `run_main` (`C3:247–250,434–441,606–626`), `enforce_capability_free` (`O2:105–119`) and `LandlockOutcome` (`O1:421–443`).
- **Check compiler invariants first.** For the proposed passes, require idempotent normalization under fixed inputs, no additional grant introduced by normalization, a binding for each emitted parameter, and a recorded disposition for each required layer. Carry the bounds and assumptions with every conclusion.

A proof of these compiler invariants concerns the specified intermediate representation. Effective cross-platform parity remains an open judgment under the evidence convention in Section 3.

---

## 6. Consolidated Empirical Evidence Ledger (All 4 Agents — 18/18 Z3 E2E, 29/29 Live Dual-Kernel Grand Slam, RQ4 Scalability & Audit Closure)

**Evidence boundary update.** Sections 1–5 above remain an unchanged static source-semantics reference over the 20 pinned compiler files (23,097 physical lines, 372 verified line-range citations, zero kernel execution). This section records the subsequent Wave-3/4/5 empirical evidence produced by executing our Z3 `5.5.0` real-compiler verifier, running the full 29/29 live macOS Darwin and Linux 6.8.0-117 kernel oracle suites against synthetic workspaces, closing all 5/5 CRITICAL Wave-4 soundness audit items (`AUD-01..05`) plus `AUD-18`, and benchmarking RQ4 Z3 scalability and Myhill-Nerode (`L3`) quotient ablation. Every empirical verdict below is anchored to four primary repo-relative artifacts (plus `runs/live-oracle-20261221/macos-live-v2.json` for live discovery provenance of `GEM-10`):

1. **Z3 E2E auto-synthesis & hardening verification**: `runs/a80eea2c7fe147089fd382fb888fbb47/e2e-discovery-report.json` (18/18 real-compiler cases across all 4 agents, Z3 `5.5.0`, `39,343.50 ms` total solve time, $D_{\text{sel}} \in [2, 5]$, $k_{\max} = 4$).
2. **Live macOS Darwin SBPL oracle**: `runs/live-oracle-20261221/macos-live-v3.json` (12/12 executed via `/usr/bin/sandbox-exec` on Darwin, **0 startup blocks**, **4/4** paired fixes live-confirmed; supersedes `macos-live-v2.json`, which independently discovered `GEM-10` live).
3. **Live Linux 6.8.0-117 `bwrap` + Landlock oracle**: `runs/live-oracle-20261221/linux-live-v2.json` (17/17 executed on Linux 6.8.0-117: 12 `bubblewrap 0.8.0` + 5 in-process Landlock LSM, **0 startup blocks**, **7/7** paired fixes live-confirmed).
4. **RQ4 Z3 scalability & Myhill-Nerode quotient-ablation benchmarks**: `runs/6e1e875470bb47a0a0d62d9b5d38a98c/scale-artifacts/scale-report.json` and `runs/6e1e875470bb47a0a0d62d9b5d38a98c/scale-artifacts/scale-tables.md` (Python 3.13.14, Z3 `5.5.0`, full run over bounded synthetic models).

**Strict zero-FP discipline.** A finding is counted as live-confirmed only when its exact oracle run completed with `exit_code == 0`, non-empty `step_outcomes` matching the predicted access trace, and zero startup failures. All 29/29 cases in `macos-live-v3.json` and `linux-live-v2.json` executed cleanly with **0/29 startup blocks** and **0.0% false positives**; every finding not covered by those 29 live cases (`SRT-3,4,6,7,8`, `CDX-3,4,6`, `GEM-7,8,9`, `OSH-1,4`, `XPLAT-1,2`) strictly remains `SOURCE-LEAD-NEEDS-*-ORACLE`.

### 6.1 Consolidated Agent × Evidence Summary (All 4 Production Agents)

| Agent (Pinned Commit) | Dedup. Findings (`findings-deep-audit.md`) | Z3 E2E Cases (`e2e-discovery-report.json`) | Live macOS Confirmed (`/usr/bin/sandbox-exec`) | Live Linux 6.8 Confirmed (`bwrap 0.8.0` / Landlock) | `LIVE-CONFIRMED-FIX` *(Before + After + Benign)* | Remaining Source Leads *(not in 29 live cases)* |
| --- | ---: | --- | --- | --- | --- | --- |
| `sandbox-runtime` (`49abe53d05cc28c6de5cf9d556aa397598608ffd`) | 8 (`SRT-1..8`) | 4 SAT (`SRT-1,2,3,5`) + 1 Neg. UNSAT (`FALSIFIED-1`) | 2 (`SRT-1, SRT-2`) + `FALSIFIED-1` refutation + benign ctrl | 1 (`SRT-5` empty `sub/.git/hooks/`*) + benign ctrl | 3 (`SRT-1`, `SRT-2`, `SRT-5`*) | 5 (`SRT-3,4,6,7,8`; plus unexecuted `SRT-5` sub-mechanisms) |
| `codex` (`ad29dc197acc3e38c27f01969b6826214825e188`) | 6 (`CDX-1..6`) | 3 SAT (`CDX-1,2,5`) + 1 Neg. UNSAT (`CDX-1-BRACE-CONTROL`) | 2 (`CDX-1` intra-`**`, `CDX-5`) + `CDX-1-BRACE-CONTROL` fix confirmed | 1 (`CDX-2` brace-glob drop w/ plain-glob `EACCES` ctrl) | 0 | 3 (`CDX-3,4,6`) |
| `gemini-cli` (`84cf74b131c2fce9c57d6f7aa7fff2602149b146`) | 10 (`GEM-1..10`) | 7 SAT (`GEM-1..6,10`) | 3 (`GEM-1`, `GEM-2`, `GEM-10`) | 4 (`GEM-3`*, `GEM-4`, `GEM-5`, `GEM-6`) | 7 (`GEM-1..6,10`† across 6 live pairs) | 3 (`GEM-7,8,9`) |
| `openshell` (`cc422a58be8d32c3909c9ac1679cb73506bd102e`) | 5 (`OSH-1..5`) | 2 SAT (`OSH-1,2`) | — *(Linux-only Landlock driver)* | 3 (`OSH-2`, `OSH-3`‡, `OSH-5`§) | 2 (`OSH-2`, `OSH-3`‡) | 2 (`OSH-1,4`) |
| **Total (4 Agents)** | **29** *(+2 `XPLAT`, +2 neg. ctrls)* | **18** (`16` SAT [`4` Day-0 + `12` NEW incl. `GEM-10`] + `2` Neg. UNSAT; **18/18 hardened UNSAT & `CERTIFIED`**) | **7** findings (`SRT-1,2`, `CDX-1,5`, `GEM-1,2,10`) + 2 neg. ctrls + 1 benign ctrl | **9** findings (`SRT-5`*, `CDX-2`, `GEM-3..6`, `OSH-2,3‡,5§`) + 1 benign ctrl | **12** findings *(across **11/11** paired live runs†)* | **13** (`2` macOS, `8` Linux, `3` dual-platform) |

**Qualifications**:
- `*` **Sub-finding scopes (`SRT-5`, `GEM-3`)**: `linux_bwrap_srt_empty_hooks_before/after` live-confirms both the empty `sub/.git/hooks/` / `rg --files` bypass ($k=1$ `create_file` 20 B persisted) and the `harden_bwrap` fix (`EROFS` + benign 13 B write preserved); other `SRT-5` sub-mechanisms (`maxDepth - 2 = 1`, `node_modules`, `DotGitKind.Absent`, `rg` timeout) remain source leads. Similarly, `linux_bwrap_gem_depth4_before/after` live-confirms the `-maxdepth 3` depth-4 `a/b/c/.env` bypass and fix; pruned-dir, symlink, and `find`-error `GEM-3` sub-mechanisms remain source-grounded.
- `†` **`LIVE-CONFIRMED-FIX` pair-to-finding mapping (11/11 paired live runs -> 12 deduplicated findings)**: All 11 paired runs across `macos-live-v3.json` (4 pairs: `macos_srt_glob_write`, `macos_srt_glob_read`, `macos_gem_ancestor`, `macos_gem_precedence`) and `linux-live-v2.json` (7 pairs: `linux_bwrap_srt_empty_hooks`, `linux_bwrap_gem_{depth4,mask_mode,missing_allow,missing_deny}`, `linux_landlock_{openshell_empty_policy,missing_target}`) executed with `exit_code == 0` and `diverged == true`, confirming fixes for **12 deduplicated findings** because `macos_gem_ancestor_before/after` simultaneously live-confirms fixes for both `GEM-10` (Step 0 `.env` `ok` -> `EPERM` via `H-SBPL-6`) and `GEM-1` (Steps 1–3 `canary.cfg` rename bypass -> `EPERM` via `H-SBPL-2`), and `macos_gem_precedence_before/after` closes both `GEM-2` (Step 3 `.git/config` `ok` -> `EPERM`) and `GEM-10` (Steps 1–2 `.env` `ok` -> `EPERM`) while preserving Step 0 benign read.
- `‡` **`OSH-3` scope**: `linux_landlock_missing_target_before/after` live-confirms `PathOpenMode::CurrentUser` silently skipping absent `read_only` target `ws/config/future.cfg` under `hard_requirement` (`rules_added=1` on `ws`=`32767` -> $k=1$ `create_file` 25 B persisted), and `harden_landlock` trimming `ws` to `28287` (stripping `MAKE_DIR|MAKE_REG|MAKE_SYM`) to return `EACCES` while preserving benign `open_read`. The complementary absent `read_write` path outside `<ws>` remains source-grounded; `OSH-1` (existing `read_only` child inside `read_write` with `rules_added=2`) strictly remains `SOURCE-LEAD-NEEDS-LINUX-ORACLE`.
- `§` **`OSH-5` scope**: `linux_landlock_refer_cross_dir` live-confirms Part A (`REFER` monotonicity blocking `rename(ro_dir/protected.cfg -> tmp/exfil.cfg)` with `EACCES` while allowing cross-RW-root `rename(rw_dir/work.txt <-> tmp/moved_work.txt)`). Part B (`open_policy_path` mutable-ancestor symlink rejection) remains source-grounded.

### 6.2 Key Aggregate Metrics, Zero-FP Accounting & Wave-4 Soundness Audit Closure

- **Z3 E2E synthesis (`runs/a80eea2c7fe147089fd382fb888fbb47/e2e-discovery-report.json`)**: `18 / 18` real-compiler cases across all 4 agents (`16 / 16` bugs Z3-synthesized — 4 Day-0 baselines + 12 new beyond Day-0, including `GEM-10` $k=1$ `OPEN_READ` in `22.3 ms` — plus `2 / 2` negative/falsified UNSAT controls `CDX-1-BRACE-CONTROL` and `FALSIFIED-1`); `18 / 18` hardened profiles verified UNSAT ($k \le 4$) with benign non-vacuity (`hardened_non_vacuous_sat=true`) and `18 / 18` independent `smt_verify` cross-checks `CERTIFIED` (including 4 fail-closed hardener rejections on `GEM-5`, `GEM-6`, `OSH-2`, and `OSH-1`); total solver time `39,343.50 ms` (`5,224.54 ms` raw + `34,118.96 ms` hardened).
- **29/29 live dual-kernel grand slam (`runs/live-oracle-20261221/macos-live-v3.json` & `linux-live-v2.json`)**: **29 / 29** cases executed cleanly (`12/12` macOS Darwin + `17/17` Linux 6.8.0-117) with **0 / 29 startup blocks**, **11 / 11 paired `LIVE-CONFIRMED-FIX`** runs (covering 12 deduplicated findings), and **0.0% FP** across all **4 / 4 production agents** and all **3 / 3 OS kernel backends** (SBPL, `bwrap 0.8.0`, in-process Landlock ABI v3). Live macOS execution in `macos-live-v2.json` also independently uncovered `GEM-10` (double-backslash raw-regex escaping at `targets/gemini-cli/packages/core/src/sandbox/macos/seatbeltArgsBuilder.ts:219,223,226`, alongside the same escaping pitfall in an early hardener pass), closing the full discovery -> Z3 synthesis -> `H-SBPL-6` hardening -> live kernel verification loop in `macos-live-v3.json`.
- **Wave-4 soundness audit closure (`rl/trunk` `361863d`)**: All **5 / 5 CRITICAL** soundness audit findings (`AUD-01`: unified Landlock additive layer algebra; `AUD-02`: initial-world consistency & non-empty bound validation; `AUD-03`: rename-binding & host-value observation projections; `AUD-04`: directional `UNKNOWN` preservation in P2; `AUD-05`: strict typed evidence channels separating dry-run, unconfined, and live kernel records) plus **`AUD-18`** (anonymous-release screening and strict fail-closed export gate) from `docs/audit/wave4-soundness-audit.md` are **CLOSED** on `rl/trunk` `361863d`, with **756 / 757** full-repo `pytest` tests passing (1 synthetic-path `/tmp` test portability item tracked).

### 6.3 RQ4 Z3 Scalability & Myhill-Nerode (`L3`) Quotient-Ablation Summary

Grounded in `runs/6e1e875470bb47a0a0d62d9b5d38a98c/scale-artifacts/scale-report.json` and `scale-tables.md` (Python 3.13.14, Z3 `5.5.0`, full run over bounded synthetic models):

- **S1 — Trace-bound scaling ($k = 1..4$, default `simplify` + `propagate-values` + SMT vs. plain Z3 solver, median of 3 runs)**: At $k=4$, default solver latency stays `8.449 ms` raw / `10.387 ms` hardened on SBPL (vs. `113.500 ms` / `121.311 ms` plain: **13.43× / 11.68×** speedup; peak **15.65×** at $k=3$ raw), `4.790 ms` / `6.398 ms` on `bwrap` (**4.24× / 3.01×**), and `5.566 ms` / `6.795 ms` on Landlock (**4.08× / 3.05×**).
- **S2 — Policy-size scaling ($R \in \{5, 10, 25, 50, 100\}$ raw grants, $k=1$, $D_{\text{sel}}(P)=2$, `|im(R)|` up to `103`)**: At $R=100$, pure Z3 solve time is `180.029 ms` (SBPL), `255.538 ms` (`bwrap`), and `282.158 ms` (Landlock); total encode + solve BMC time is `1,054.603 ms` (SBPL), `4,773.160 ms` (`bwrap`), and `1,113.918 ms` (Landlock); compiler hardening remains `1.769–2.614 ms` and residual DFA construction `7.357–7.541 ms`.
- **S3 — Myhill-Nerode (`L3`) quotient contraction ablation (SBPL P1 at $k=1$, recursive path depths $d \in \{3, 6, 10, 15\} \to d'=2$, nodes $N \in \{4, 7, 11, 16\} \to N'=3$)**: Contracted and full worlds produce identical verdicts (`raw=sat`, `hardened=unsat`) at every depth. At $d=15$ (`81.25%` node reduction, `16 -> 3` nodes), median solve time drops from `11.796 ms` to `1.484 ms` (**7.95×** speedup, raw) and from `10.448 ms` to `1.335 ms` (**7.83×** speedup, hardened), staying flat at `1.250–1.487 ms` across all tested depths $d \in [3, 15]$.
- **S4 — Property-check latency ($n=72$ queries: 12 P1, 48 P2, 12 P3)**: Pooled median `p50` (and `max`) latency is `2.764 ms` (`4.391 ms`) for P1, `2.772 ms` (`7.706 ms`) for P2, and `2.195 ms` (`4.088 ms`) for P3; pooled by backend (`n=24` each), `p50` is `1.907 ms` (`bwrap`), `1.974 ms` (Landlock), and `4.022 ms` (SBPL).

### 6.4 Cross-Reference to the Wave-1..5 Audit Suite

| Document | Role in the Wave-1..5 Audit & Verification Suite |
| --- | --- |
| `docs/audit/findings-deep-audit.md` | Full source-grounded catalog of all 29 deduplicated findings (`SRT-1..8`, `CDX-1..6`, `GEM-1..10`, `OSH-1..5`), P2 divergence matrix (Table 2, `DIV-1..17`), P3 host config-sink matrix (Table 3), and complete 18-case Z3 E2E + 29/29 live dual-kernel grand slam reconciliation tables (Section 6). |
| `docs/openshell-prover-analysis.md` | Source-grounded scope delimitation of OpenShell's policy prover and Landlock lowering semantics at commit `cc422a58be8d32c3909c9ac1679cb73506bd102e`, establishing orthogonality to mutable multi-backend compiler verification. |
| `docs/related-work.md` | Primary-source bibliographic and vulnerability/issue-tracker verification ledger situating this work against prior sandbox analysis and policy verification literature. |
| `docs/audit/wave4-soundness-audit.md` | Wave-4 soundness audit of Z3 engines, small-scope bounds, hardeners, extractors, and evidence channels (`AUD-01..05` 5/5 CRITICAL + `AUD-18` closed on `rl/trunk` `361863d`); defines model-boundary qualifications that govern all Z3 UNSAT / `CERTIFIED` claims above. |
| `docs/wave4-adversarial-audit.md` | Wave-4 cross-family adversarial audit and post-fix regression verification (`D1–D4` `FIXED-AND-VERIFIED`, `A3` `MODEL-BOUNDARY` documented). |
| `docs/audit/related-work-and-catalog-audit.md` | Companion Wave-4 audit tracking citation integrity, related-work claims, and catalog consistency across the documentation suite. |
| `docs/formal-semantics.md` | Unified formal operational semantics for SBPL, Bubblewrap, and Landlock (properties P1–P3 and conditional small-scope completeness Theorem T1). |
