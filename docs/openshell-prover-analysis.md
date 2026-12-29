# OpenShell's Policy Prover: Architecture, Verification Scope, and Landlock Lowering Semantics

**Purpose.** This document is a source-grounded study of the formal-verification machinery shipped
inside the OpenShell agent sandbox, written to (a) delimit precisely what that machinery already
proves, (b) establish that our research problem is orthogonal rather than subsumed, and (c) give our
formal-semantics team an implementation-faithful reference for the Landlock rule-lowering pipeline
so that the mechanised model cannot drift from the enforcement code it claims to model.

**Analysis target and citation convention.** All citations are against the pinned local checkout
recorded in `targets-manifest.json` (`repos.openshell`): upstream `ai-openshell/openshell`, commit
`cc422a58be8d32c3909c9ac1679cb73506bd102e`, commit date `2026-12-19 10:00:52 +0000`, checkout path
`targets/openshell`. Throughout, a citation of the form `crates/.../file.rs:NN` is **relative to that
checkout root**. A citation that gives only a bare file name (`landlock.rs:NN`, `mod.rs:NN`) is a
**short form**, and resolves to the most recently fully-qualified path for that file name in the
same paragraph, table cell or numbered step — failing that, to the path given in the enclosing
section heading (so a bare `landlock.rs:NN` under §4 is
`crates/openshell-sandbox/src/sandbox/linux/landlock.rs:NN`). Several files in this checkout share
the basenames `mod.rs`, `lib.rs` and `process.rs`, so a short form must never be resolved by
basename alone. Line numbers were re-read and re-verified against the files on disk at the pinned
commit; any later upstream revision invalidates them and must be re-pinned before reuse.

**Terminology.** OpenShell ships *two unrelated analyses* under the "prover" name plus a third under
the Cedar banner. To avoid the ambiguity that pervades the upstream README, this document uses:

* **PR-prover** — the *proposal-risk* path: `prove()` in
  `crates/openshell-prover/src/lib.rs:42`, built on `model.rs` + `queries.rs`.
* **BC-prover** — the *boundary-containment* path: `check_within_boundary()` in
  `crates/openshell-prover/src/containment.rs:385`, exposed by the
  `openshell-prover-cli` binary.
* **Cedar-SymCC** — `crates/openshell-policy-cedar-analysis`, the Cedar symbolic-compiler
  implication checker.

Upstream itself marks the first two as answering different questions and keeps them deliberately
independent (`crates/openshell-prover/README.md:11-15`;
`crates/openshell-prover/src/containment.rs:6-7`).

---

## 1. Executive Summary and Research Positioning Matrix

### 1.1 What OpenShell already proves

OpenShell's verification effort is, without exception, **a policy-document comparison and
policy-document risk-triage effort over network authority**. Three decision procedures exist:

1. **PR-prover** encodes a policy's *network* rules, a credential-presence set, and a
   binary-capability registry as Z3 Booleans, then enumerates `(binary, endpoint)` pairs and emits
   one of four categorical findings per reachable credentialed path
   (`crates/openshell-prover/src/queries.rs:77-248`). Its purpose is to gate auto-approval of
   agent-authored policy proposals at the gateway, not to establish a safety theorem
   (`crates/openshell-prover/README.md:71-74`).

2. **BC-prover** decides whether a fully composed candidate policy's *modelled authority* is a
   subset of an operator-supplied boundary policy's, over five declared domains — `filesystem`,
   `network_l4`, `network_rest`, `process`, `landlock`
   (`crates/openshell-prover/src/containment.rs:222-228`). The network part is a genuine
   universally-quantified SMT query over a symbolic request
   (`crates/openshell-prover/src/containment.rs:537-541`); the other four domains are decided by
   *syntactic* comparisons (§3.2).

3. **Cedar-SymCC** answers `implies(narrower, wider)` for Cedar policy sets over *every request the
   sandbox Cedar schema admits*, by compiling both sets with Cedar's symbolic compiler and
   discharging the obligation to cvc5 (`crates/openshell-policy-cedar-analysis/src/lib.rs:144-206`).

### 1.2 What OpenShell does not attempt

Three omissions are load-bearing for our positioning, and each is **stated by upstream itself**, not
inferred by us:

* **The filesystem authority relation is not decided.** `path_is_covered` treats a candidate path as
  covered only when the boundary names `/` or the *byte-identical* string
  (`crates/openshell-prover/src/containment.rs:1474-1478`). Any other relationship — including the
  textbook case of `/usr/bin` under a boundary `/usr` — is answered
  `unsupported_policy_shape`/`unresolved_filesystem_path`, with the reason given verbatim as
  *"Landlock resolves paths in the sandbox. Lexical descendants can point outside an ancestor, and
  unrelated paths can alias it."* (`crates/openshell-prover/src/containment.rs:1460-1468`). OpenShell
  therefore **declares the mutable-POSIX-filesystem containment question open and refuses it**,
  which is exactly the question our work decides.

* **Landlock rule lowering is not verified.** The `landlock` coverage domain compares exactly one
  authored field — `compatibility` ∈ {`best_effort`, `hard_requirement`} — and only in the direction
  "boundary demands hard, candidate offers best-effort ⇒ Exceeds"
  (`crates/openshell-prover/src/containment/execution.rs:81-96`). The authored Landlock schema
  contains that single field and nothing else
  (`crates/openshell-policy-schema/src/lib.rs:229-234`). The module's own docstring states the
  check *"does not attest successful Landlock installation"*
  (`crates/openshell-prover/src/containment/execution.rs:4-5`), and the CLI README repeats that a
  passing check *"does not attest that a running sandbox installed its restrictions"*
  (`crates/openshell-prover-cli/README.md:39-40`).

* **No kernel is ever consulted.** The only differential oracle in the prover's test suite replays
  counterexamples against the network supervisor's **Rego** policy under `regorus`
  (`crates/openshell-prover/tests/runtime_parity.rs:13-14, 26-91`), i.e. against a *userspace L7
  proxy policy engine*. There is no `sandbox-exec`, `bwrap`, or `landlock_add_rule` oracle anywhere
  in the verification crates. Cedar-SymCC likewise validates against the Cedar schema, not a kernel.

### 1.3 Our orthogonal problem

Our research problem is the **soundness of multi-backend OS filesystem-confinement policy
*compilers*** — the lowering from one declarative policy into macOS Seatbelt SBPL, Linux Bubblewrap
mount-namespace construction, and Linux Landlock `PathBeneath` rule sets — modelled over a
**mutable POSIX filesystem transition system** in which `rename`, `unlink`, `symlink`, `link`,
`creat`, and `mkdir` relabel the very path→inode map the policy is written against, and validated by
a **zero-false-positive kernel oracle** — macOS Seatbelt via `/usr/bin/sandbox-exec`, and Linux 6.8
`bwrap` and Landlock. OpenShell's artefacts are a *consumer* of such a guarantee (its BC-prover
punts to "sandbox path resolution"), never a provider of one.

### 1.4 Positioning matrix

| Dimension | PR-prover (`prove`) | BC-prover (`check_within_boundary`) | Cedar-SymCC (`Analyzer::implies`) | **This work** |
|---|---|---|---|---|
| **Verification input** | One authored policy YAML + credential descriptor YAML + binary registry YAML (`lib.rs:42-63`) | Two authored policy documents: boundary and candidate (`containment.rs:385-394`) | Two Cedar policy-set source texts (`lib.rs:144`) | One policy + the *compiler* that lowers it, per backend |
| **Property decided** | "Does a credentialed/link-local/L7-bypass reach path exist?" — categorical triage, 4 named categories (`finding.rs:28-33`) | "Is candidate authority ⊆ boundary authority, over 5 declared domains?" (`containment.rs:222-228`) | "Does every request `narrower` permits, `wider` also permit?" (`lib.rs:128`) | "Does the compiled artefact enforce exactly the denotation of the source policy, under filesystem mutation?" — answered by *bounded* queries over a declared finite instantiation, not universally |
| **Formal domain** | Propositional: ground Boolean facts per `(binary, endpoint, port)` and `(binary, host)` (`model.rs:52-58`) | Many-sorted FOL fragment: strings + regular constraints + 128-bit bitvectors + `Int` port (`containment.rs:365-375`, `containment/ip.rs:30-33`) | Cedar's symbolic semantics over the sandbox schema's entity/context types (`sandbox.cedarschema:1-145`) | Transition system over a path→inode store; policy denotation as a predicate on (operation, resolved path) |
| **Solver / decision procedure** | Z3 0.22.0 as an *assignment checker*: each variable is asserted as a unit literal (`model.rs:133-135, 156-183, 193-216`), then `check_sat` per path (`model.rs:283-289`) | Z3 0.22.0 `QF_SLIA`+`QF_BV`, plus two solver-free shortcuts that run in *opposite* directions: a structural-containment fast path to `Within` (`containment.rs:707-725`), and up to 8 concrete replayed witnesses that can only yield `Exceeds` and never establish containment (`containment.rs:596-657`, bounded by `.take(8)` at `:608`) | cvc5 1.3.1 as an out-of-process `LocalSolver`, one process per check, `--tlimit` (`lib.rs:235-245`; version asserted in `tests/implies.rs:99`) | Bounded SMT queries over the mutation-closed path algebra, with backend-specific lowering axioms; a *conditional* small-scope completeness theorem licenses the bound, under its stated hypotheses rather than universally |
| **Filesystem transition semantics** | **None.** `FilesystemPolicy` is parsed (`policy.rs:164-194`) but never encoded; `build()` indexes only endpoints and binaries (`model.rs:87-93`), and `check_credential_safety` deliberately ignores it (`queries.rs:72-74`) | **None.** Static string comparison only; ancestry and aliasing explicitly out of model (`containment.rs:1460-1478`) | Static hierarchy only: `entity FilesystemPath in [FilesystemPath]`, actions `ReadFile`/`WriteFile` with empty context (`sandbox.cedarschema:19, 43-55`) | **Core contribution:** `rename`/`unlink`/`symlink`/`link`/`creat`/`mkdir` as transitions of a mutable path→inode store, explored by bounded SMT queries; setup-time vs. run-time path existence distinguished |
| **Multi-backend equivalence** | None; single backend-agnostic policy view | None; a Landlock-only `compatibility` flag is the sole backend-aware field (`execution.rs:81-96`) | None; Cedar schema is backend-agnostic | **Core contribution:** SBPL ↔ bwrap ↔ Landlock divergence as a property decided per bounded query, each reported divergence then re-checked by differential conformance against the live backends |
| **Runtime oracle** | None | Rego/`regorus` replay of counterexamples against `openshell-supervisor-network/data/sandbox-policy.rego` (`tests/runtime_parity.rs:13-14, 160-208`) — userspace proxy, not kernel | None beyond cvc5 version + schema-coverage smoke test (`tests/schema_coverage.rs:34-52`) | **Concrete differential conformance runs against live kernels** — macOS Seatbelt (`/usr/bin/sandbox-exec`) and Linux 6.8 `bwrap`/Landlock — under zero-false-positive discipline: nothing is reported as a violation until its witness replays on the kernel |
| **Result lattice / failure mode** | `Ok(0)`/`Ok(1)`/`Err` on inconsistency or `Unknown` (`lib.rs:34-48`; `model.rs:274-280`) | Closed 4-state `Within`/`Exceeds`/`Unsupported`/`Inconclusive`; 9 stable reason codes (`containment.rs:160-188, 350-355`) | `Holds` / `Violated(ce)` / 4 error variants (`lib.rs:56-92`) | Verified-within-the-stated-bounds / counterexample-with-replayed-kernel-witness / out-of-fragment |

### 1.5 Positioning claim

OpenShell is best read as **strong related work on the policy-comparison layer and as independent
evidence that the filesystem layer is the open problem**. Its BC-prover is a careful, fail-closed,
engineering-grade subset check over *network* authority whose authors chose to answer `Unsupported`
rather than guess at filesystem-path containment. That choice is a feature of their system and a
citation for ours: the authority relation over a mutable POSIX namespace, lowered differently by
three kernel mechanisms, is left undecided by the most sophisticated sandbox-policy prover currently
shipping in a production agent.

---

## 2. Architecture of `openshell-prover`, `openshell-prover-cli`, and `openshell-policy-cedar-analysis`

### 2.1 Crate graph and solver dependencies

| Crate | Solver dependency | Declared at |
|---|---|---|
| `openshell-prover` | `z3` (workspace) with optional `vendored-z3` / `prebuilt-z3` features | `crates/openshell-prover/Cargo.toml:13-18` |
| `openshell-prover` (dev) | `regorus 0.9` (`std`, `arc`, `glob`), `openshell-core` | `crates/openshell-prover/Cargo.toml:27-30` |
| `openshell-prover-cli` | none directly; re-exports the two Z3 features | `crates/openshell-prover-cli/Cargo.toml:17-23` |
| `openshell-policy-cedar-analysis` | `cedar-policy`, `cedar-policy-symcc` (fork `ai-openshell/cedar`, rev `3cba25c8…`) | `crates/openshell-policy-cedar-analysis/Cargo.toml:14-15`; workspace pin at `Cargo.toml:119-120` |

Pinned versions (`Cargo.lock`): `z3 0.22.0` / `z3-sys 0.14.0` (`Cargo.lock:10172-10193`),
`cedar-policy 4.13.0` and `cedar-policy-symcc 0.7.0` from the fork
(`Cargo.lock:1088-1090, 1149-1151`), `landlock 0.4.4` (`Cargo.lock:3708-3711`),
`seccompiler 0.5.0` (`Cargo.lock:7481-7484`).

Note the asymmetry that matters for our evaluation design: **the two Z3-based analyses live in the
same crate but share no model code**, and the Cedar analysis uses a *different solver family* (cvc5)
through a *different front end* (Cedar SymCC) against a *different policy language*.

### 2.2 PR-prover data flow (authored YAML → Z3 → findings)

```
policy.yaml ──parse_policy──► PolicyDocument ──project_policy──► PolicyModel
credentials.yaml ──load_credential_set_{embedded,from_dir}──► CredentialSet
registry/binaries/*.yaml ──load_{embedded_,}binary_registry──► BinaryRegistry
                                   │
                                   ├── build_model ──► ReachabilityModel (Z3 Solver + 6 Bool maps)
                                   └── run_all_queries ──► Vec<Finding> ──apply_accepted_risks──► render_*
```

Stage-by-stage:

1. **Parse.** `parse_policy` delegates to the shared bounded schema parser
   `openshell_policy_schema::parse_policy_file(path, ParseLimits::default())`, then projects into a
   prover-local model (`crates/openshell-prover/src/policy.rs:259-305`). The projection is lossy by
   design: it keeps `access`, `protocol`, and individual L7 rules that the protobuf representation
   strips (`crates/openshell-prover/src/policy.rs:6-8`). A missing `version` and unknown authored
   fields are both rejected (`crates/openshell-prover/src/lib.rs:148-151`). An *absent*
   `filesystem_policy` yields `include_workdir: true` whereas an explicitly empty object yields
   `false` (`crates/openshell-policy-schema/src/lib.rs:1110-1118`, asserted in
   `crates/openshell-prover/src/lib.rs:122-145`).

2. **Index.** `ReachabilityModel::build` runs five passes in order: `index_endpoints`,
   `index_binaries`, `encode_policy_allows`, `encode_l7_enforcement`, `encode_binary_capabilities`
   (`crates/openshell-prover/src/model.rs:87-93`). Endpoints are keyed by
   `(policy_name, endpoint_index, port)` with the authored rule name **length-prefixed** so that a
   rule named `rule:2001` cannot alias a rule `rule` with host `2001:db8::1`
   (`crates/openshell-prover/src/model.rs:25-37`, regression test at
   `crates/openshell-prover/src/model.rs:336-349`). Ports are expanded through
   `effective_ports()`, which prefers a non-empty `ports` list, falls back to a positive `port`, and
   otherwise yields the empty vector (`crates/openshell-prover/src/policy.rs:107-115`).

3. **Encode.** Every Boolean is created *and immediately asserted as a unit literal*: policy-allow
   facts are asserted true (`crates/openshell-prover/src/model.rs:133-135`); `l7_enforced` and
   `l7_allows_write` are asserted to the statically computed truth value
   (`crates/openshell-prover/src/model.rs:156-183`); the three binary-capability flags likewise
   (`crates/openshell-prover/src/model.rs:193-216`). The one genuinely compositional formula is
   `can_exfil_via_endpoint`:

   ```
   has_access ∧ can_exfiltrate ∧ ( (¬l7_enforced ∧ can_construct_http)
                                 ∨ (l7_allows_write ∧ can_construct_http)
                                 ∨ bypasses_l7 )
   ```
   (`crates/openshell-prover/src/model.rs:262-270`).

   **Assessment for our paper.** Because every atom is a ground unit literal, the Z3 query is
   decidable by constant folding; Z3 functions here as a well-typed evaluation engine with an
   `Unknown` escape hatch, not as a search procedure. This is defensible engineering — and it is
   also the precise sense in which the PR-prover is *not* a symbolic verifier. We should say this
   plainly and without overstatement when positioning against it.

4. **Query.** `check_credential_safety` first calls `model.validate()`, which maps `Unsat` to
   *"inconsistent reachability model"* and `Unknown` to *"reachability model validation
   inconclusive"* (`crates/openshell-prover/src/model.rs:274-280`) — i.e. the entrypoint refuses to
   return an empty finding list in place of an undecided result, and the README makes propagating
   that error a caller obligation (`crates/openshell-prover/README.md:191-193`). It then iterates
   `binary_paths × endpoints`, skipping binaries whose registry entry has
   `can_exfiltrate == false`, and triages each satisfiable path through a strict precedence:
   link-local/metadata first and exclusively (`queries.rs:104-118`), then un-credentialed reach
   dropped (`queries.rs:121-123`), then L7-bypass (`queries.rs:126-142`), then the
   reach/capability pair (`queries.rs:148-181`). `run_all_queries` is a one-line alias
   (`crates/openshell-prover/src/queries.rs:272-274`).

5. **Accepted-risk filtering.** `apply_accepted_risks` matches on `query` first, then on optional
   `binary` and `endpoint` fields, where an empty field is a wildcard
   (`crates/openshell-prover/src/accepted_risks.rs:82-92`). The three-way outcome is important for
   soundness: a finding is marked `accepted` only when **all** its paths match; if some match, the
   finding survives with the *unmatched* paths retained; if none match it is returned untouched
   (`crates/openshell-prover/src/accepted_risks.rs:126-156`). A path-less finding is accepted on a
   bare query match (`crates/openshell-prover/src/accepted_risks.rs:116-123`), and the exit code is
   `1` whenever any unaccepted finding exists, path-less or not
   (`crates/openshell-prover/src/lib.rs:30-32`, test at
   `crates/openshell-prover/src/lib.rs:487-501`).

6. **Report.** `render_compact` / `render_report` are terminal renderers
   (`crates/openshell-prover/src/report.rs:78-120`); `finding_shorthand` emits one
   `"<category>: <detail>"` line per path for the gateway's persisted `validation_result`
   (`crates/openshell-prover/src/report.rs:42-70`).

**Registries.** The binary registry is embedded at compile time via
`include_dir!("$CARGO_MANIFEST_DIR/registry")` (`crates/openshell-prover/src/registry.rs:16`) with a
filesystem override (`registry.rs:224-244`). Lookup is exact-match, then glob, then a **fail-open
unknown descriptor with `can_exfiltrate: true` and `can_construct_http: true`**
(`crates/openshell-prover/src/registry.rs:136-157`) — conservative in the direction of raising
findings. The shipped registry covers nine binaries; `git`, `ssh`, and `nc` carry `bypasses_l7: true`
(`registry/binaries/git.yaml:10,18`, `registry/binaries/ssh.yaml:10`,
`registry/binaries/nc.yaml:10`), while `curl`, `wget`, `gh`, `node`, `python3`, and `claude` do not.
The single API capability registry is `registry/apis/github.yaml` (`api: github`,
`host: api.github.com`, lines 4-5), consumed through `CredentialSet::api_for_host`, which prefers
exact host match and falls back to wildcard overlap
(`crates/openshell-prover/src/credentials.rs:153-166`). Credential host matching replicates the
runtime's label-wise wildcard semantics, including a leading `**` that matches one *or more* leading
labels and intra-label partial globs in any position
(`crates/openshell-prover/src/credentials.rs:169-259`). Upstream is explicit that accepted-risk
files, credential descriptors, and binary registries are **separate file formats with their own
serde definitions, not part of the authored policy schema**
(`crates/openshell-prover/README.md:170-172`).

### 2.3 BC-prover data flow (boundary vs. candidate)

`check_within_boundary_inner` is the whole algorithm and is worth reading as a decision cascade
(`crates/openshell-prover/src/containment.rs:405-466`):

| Step | Call site | Effect |
|---|---|---|
| 0 | `preflight_and_validate_policies` (`containment.rs:411-416`, impl `468-513`) | cancellation → aggregate resource limits → zero-timeout → per-policy shape validation, **in that precedence order** (comment at `478-480`) |
| 1 | `unresolved_workdir_reason` (`418-420`, impl `1261-1293`) | candidate relies on an unresolved image workdir the boundary lacks, or vice versa ⇒ `unresolved_workdir` |
| 2 | `execution::check` (`421-424`) | **definitive** process/Landlock violations short-circuit immediately |
| 3 | `boundary == candidate` (`425-427`) | structural equality ⇒ `Within` without solving |
| 4 | `check_filesystem` (`428-431`, impl `1424-1472`) | **definitive** filesystem `Exceeds` short-circuits |
| 5 | `for binary_identity_required in [false, true]` (`433-455`) | two network solve modes; the strict mode is gated by `has_ambiguous_candidate_binary_path` ⇒ `unresolved_binary_path` |
| 6 | `unresolved_exact_deny_symlink` (`456-462`) | boundary *deny* rules reachable only through an image-specific exact-binary symlink ⇒ `unresolved_binary_path` |
| 7 | `execution_result.or(filesystem_result).unwrap_or(Within)` (`463-465`) | non-definitive `Unsupported` results are reported **only after** the network query proves containment |

Step ordering is itself a tested specification: definite network expansion must precede symlink
uncertainty (`containment.rs:2593`), an unresolved identity change must not mask a definitive
execution violation (`containment/execution.rs:153-168`) nor a filesystem expansion
(`containment/execution.rs:171-180`), and cancellation must precede resource limits and validation
(`containment.rs:3061`).

**Network solving** (`solve_network_mode`, `containment.rs:517-596`) tries three procedures in
increasing cost:

* `network_is_structurally_contained` — a solver-free sufficient proof, valid only when the boundary
  has no deny rules at all (`containment.rs:707-725`), both endpoints are REST with equal host (case
  -insensitive), equal `path`, equal `allowed_ips`, candidate ports ⊆ boundary ports, and **neither**
  side uses an `access` preset or deny rules (`containment.rs:746-773`). Method containment admits
  `*`, case-insensitive equality, and `GET ⊒ HEAD` (`containment.rs:775-779`); path containment is
  deliberately limited to equality, `**`, and a terminal `/**` prefix with a segment boundary
  (`containment.rs:781-795`).
* `concrete_network_witness` — up to **8** candidate endpoints are instantiated into concrete
  requests by replacing `**`/`*` with `a`, then each is replayed through the full predicate
  (`containment.rs:599-657`). Failure to find one never establishes containment (docstring,
  `596-598`).
* The symbolic query: assert
  `policy_allows(candidate) ∧ ¬policy_allows(boundary)` and `simplify()`
  (`containment.rs:537-543`). `Unsat` ⇒ `Within`; `Unknown` ⇒ `Inconclusive` with the reason code
  split on whether Z3's `reason_unknown` mentions "timeout" (`containment.rs:567-577`); `Sat` ⇒
  decode a counterexample and **re-validate it against the concrete predicate** before publishing
  (`containment.rs:578-592`).

**The symbolic action** has nine components — `binary`, `ancestor_binary`, `host`, `port`, `layer`,
`method`, `path`, a 128-bit `SymbolicIp`, and `trusted_gateway`
(`containment.rs:365-375`, `799-812`). Its domain axioms
(`assert_action_domain`, `containment.rs:814-845`) deserve attention because they encode runtime
assumptions:

* Binary and ancestor-binary strings are constrained to `/**` glob shape with length ≤ 4096, **only
  in strict mode** (`818-825`).
* `action.host` is left deliberately *unconstrained*, because the runtime applies host globs to raw
  proxy input before DNS validation (comment, `826-828`).
* `1 ≤ port ≤ 65535`; `layer ∈ {l4, rest}`; `method ≠ ""` (`829-832`).
* `path` must start with `/`, have length ≤ 4096, and must not contain `//`, `/./`, `/../`, `;`,
  `?`, `#`, nor equal/end with `/.` or `/..` (`833-844`). This is a **path-canonicalisation
  assumption pushed into the action domain** and is directly relevant to our threat model.
* The IP domain axiom forces the high 96 bits to zero for non-v6 addresses
  (`containment/ip.rs:51-57`).

**Allow/deny composition.** `policy_allows = (⋁ rule_allows) ∧ ¬(⋁ rule_denies) ∧ ip::policy_allows`
(`containment.rs:848-870`). Deny is REST-only and requires a non-empty `deny_rules` list
(`containment.rs:932-947`). Binary matching disjoins the glob regex over *both* `binary` and
`ancestor_binary` (`containment.rs:902-917`) — i.e. process-ancestry authority is modelled.
Endpoint-path selectors mirror `openshell_core::endpoint_path` rather than the REST rule matcher,
including the "Rust glob consumes the slash after `**`" quirk (`containment.rs:976-1006`), and glob
compilation into Z3 regular expressions distinguishes *segment-local* stars (REST rules) from
*separator-crossing* stars (endpoint selectors) (`containment.rs:2165-2248`). The non-separator
wildcard is built as `complement(Σ*·sep·Σ*) ∩ complement(ε)` so wildcards keep Unicode reach
(`containment.rs:2234-2248`).

**Destination-address semantics** (`containment/ip.rs:233-314`) model the explicit proxy: three
always-blocked v4 ranges and three v6 (`ip.rs:15-16`), ten additional "internal" v4 ranges plus
`fc00::/7` (`ip.rs:17-27, 105-112`), IPv4-mapped-v6 forms of each (`ip.rs:86-95`), a Kubernetes
control-plane port set `{2379, 2380, 6443, 10250, 10255}` (`ip.rs:245-246`), and a trusted-gateway
branch keyed on three host aliases, which permits link-local *except* `169.254.169.254/32`
(`ip.rs:275-292`). Wildcard hosts that could alias an IP literal are refused outright
(`ip.rs:175-188`).

**Witness integrity.** `model_string_exact` decodes a Z3 string only if re-encoding reproduces the
identical solver value, and refuses any decoding containing `\u{` because the Rust binding cannot
distinguish that serialisation from literal text
(`containment.rs:1094-1106`). Decoded witnesses must additionally pass
`is_canonical_runtime_binary_path` (`1148-1150`), `is_canonical_dns_host` (≤ 253 bytes, labels ≤ 63,
`[a-z0-9-_]`, no leading/trailing hyphen — `1152-1166`), `is_http_method` (RFC-7230 tchar set —
`1168-1190`), and `is_canonical_rest_path` (printable ASCII `0x21..=0x7e`, no `//`, `;`, `?`, `#`,
no `.`/`..` segments, uppercase-only percent-encoding of non-`pchar` bytes — `1192-1259`). A witness
that fails any of these yields `invalid_witness`/`Inconclusive`, never silence
(`containment.rs:581-592`; README note at `crates/openshell-prover/README.md:28-30`).

**Resource limits.** Eight aggregate bounds are enforced before any model construction:
`MAX_RULES = 1024`, `MAX_ENDPOINTS = 4096`, `MAX_BINARIES = 4096`,
`MAX_PORT_ENTRIES = 65536`, `MAX_L7_RULES = 16384`, `MAX_IP_RANGES = 4096`,
`MAX_PATTERN_BYTES = 4 KiB`, `MAX_TOTAL_PATTERN_BYTES = 1 MiB`
(`containment.rs:36-43`; accounting at `1934-2071`).

### 2.4 Boundary-versus-candidate framing and its API contract

`ContainmentPolicy` holds exactly five projected fields — `filesystem_policy`, `network_policies`,
`landlock`, `process`, `network_middlewares` (`containment.rs:60-66`). Parsing rejects
`endpoint_settings` (Cedar-API-only, `containment.rs:94-102`), requires absolute filesystem paths,
rejects any `..` segment, and normalises through the shared runtime helper
(`containment.rs:113-131`). The presence of `network_middlewares` makes the whole policy
`unsupported_policy_shape` (`containment.rs:1524-1528`).

The published API-stability contract (`crates/openshell-prover/README.md:32-69`) is unusually
precise and worth citing as related work on *verifier API soundness*: `ReasonCode`, `CheckDomain`,
`Protocol`, and `Counterexample` are `#[non_exhaustive]` and open to new variants; `CheckOptions`,
`CheckCoverage`, `WithinEvidence` are open to new fields; **`CheckResult` is intentionally closed to
four states** and adding one is a breaking change; callers must treat unknown values as fail-closed
and must authorise only on `Within`. The `coverage.domains` list is the machine-readable declaration
of modelled authority. The `CheckOptions` struct is additionally protected by a `compile_fail`
doctest forbidding struct-literal construction (`containment.rs:139-144`).

### 2.5 `openshell-prover-cli`

A thin synchronous adapter (`crates/openshell-prover-cli/README.md:8`) exposing one subcommand,
`check <candidate> --boundary <file> [--output text|json] [--timeout 10s]`
(`src/main.rs:36-52`). Notable properties:

* **Input hardening.** 4 MiB cap enforced *twice* — on metadata and on a `take(MAX+1)` read — with a
  regular-file check before and after `open`, and `O_NONBLOCK` on Unix specifically to close the
  FIFO-substitution race so a named pipe cannot hang the process before cancellation is observable
  (`src/main.rs:23, 223-284`; test `fifo_input_is_rejected_without_blocking`, `tests/cli.rs:532`).
* **Cancellation.** `SIGINT` is registered both as a conditional shutdown (code 130) and as a flag
  (`src/main.rs:116-131`), and the engine disables Z3's own `ctrl_c` handler whenever a cancellation
  flag is supplied so Z3 cannot steal the handler mid-`check()`
  (`containment.rs:555-559`); a watcher thread calls `handle.interrupt()`
  (`containment.rs:676-698`).
* **Exit-code lattice.** `0` within, `1` exceeds, `2` usage/input/internal, `3`
  unsupported-or-inconclusive, `130` cancelled (`crates/openshell-prover-cli/README.md:17-25`;
  `src/main.rs:319-356`).
* **Versioned JSON contract.** `schema_version: 1` versions the JSON shape while `prover_version`
  identifies the implementation (`src/main.rs:60-72, 357-368`), and the text form prints
  `coverage: domains=…`. The CLI test suite pins the exact domain list
  `["filesystem","network_l4","network_rest","process","landlock"]` and the exact text line
  (`tests/cli.rs:80-86, 108-112`) and pins counterexample JSON shapes for the `process`, `landlock`,
  and `network` domains (`tests/cli.rs:130-178`).
* **Unknown-counterexample fail-closed.** An unrecognised `Counterexample` variant is an error, not
  a rendered guess (`src/main.rs:429`).
* **Terminal-escape hygiene.** All interpolated strings pass through `escape_terminal`
  (`src/main.rs:523-533`; test `tests/cli.rs:518`).

Fixtures (`tests/fixtures/`) are minimal by design: filesystem boundary/candidate pairs, a
process-root escalation, a Landlock `best_effort` downgrade, an IPv6 `allowed_ips` candidate, an
underscore host, a non-ASCII binary selector, and malformed/unsupported inputs. The Landlock fixture
pair — `boundary-execution.yaml:8-9` (`hard_requirement`) versus
`candidate-landlock-best-effort.yaml:8-9` (`best_effort`) — is the **entire** Landlock test surface.

### 2.6 `openshell-policy-cedar-analysis`

`Analyzer::implies(narrower, wider)` (`src/lib.rs:144-162`) is a genuine universally-quantified
check: `compile_envs` enumerates **every request environment the schema admits** and compiles both
policy sets per environment (`src/lib.rs:258-282`), then `solve_implies` runs
`check_implies_with_counterexample_opt` per environment, returning the first violation with its
action id and the Cedar-printed request plus entities (`src/lib.rs:189-206`).

Operational envelope: bounded concurrency via a semaphore (`max_concurrent_checks: 2` by default),
a `queue_timeout` of 5 s mapping to `AnalysisError::Busy`, and a `check_timeout` of 10 s mapping to
`TimedOut` (`src/lib.rs:28-52, 145-162`). Parsing and symbolic compilation run on a dedicated thread
that holds its slot even after the check times out, so compilation can never outnumber the slots
(`src/lib.rs:164-187`); the stack is sized at twice what the engine grants for loading, because
symbolic compilation recurses over each expression twice (`src/lib.rs:284-291`). The solver is a
fresh out-of-process cvc5 per check with `--lang smt --tlimit=<ms>` and `kill_on_drop`
(`src/lib.rs:235-245`). The docstring is explicit that **policy enforcement never depends on
analysis; callers decide what an unavailable answer means** (`src/lib.rs:11-14`).

The analysed language is the sandbox Cedar schema
(`crates/openshell-policy-cedar-schema/schema/sandbox.cedarschema`), whose **entire filesystem
surface** is: one hierarchical entity `FilesystemPath in [FilesystemPath]` (line 19) and two actions
`ReadFile` / `WriteFile`, each with `context: {}` (lines 43-55). Network surface is richer:
`NetworkEndpoint` with `host`/`port`/`protocol`/`host_port` (23-34), `NetworkConnect` with
`binary_path`, `ancestors`, `binary_aliases`, `binary_globs`, optional `destination_ip` (84-95), and
`HttpRequest` with sixteen context fields covering method/path/command, JSON-RPC, MCP, GraphQL, and
tag-based query parameters (122-144). The `Process` principal explicitly **has no working
directory** (comment, lines 8-9).

Tests: `tests/implies.rs` checks that adding a `forbid` narrows (`38-46`), that the reverse direction
produces a counterexample naming `/bin/bash` (`48-59`), that an ill-typed policy is refused (`61-69`),
that a missing solver is `Unavailable` (`71-78`), that a 1 ms budget yields `TimedOut` (`80-93`),
that the solver self-reports `cvc5 version 1.3.1` (`95-100`), and that over-bound source text is
refused before parsing (`102-121`). `tests/schema_coverage.rs:34-52` compiles one policy exercising
every schema construct and verifies a real widening (`10.0.5.0/24` → `10.0.0.0/16`) is caught.
**All of these tests are silently skipped unless `CVC5` names an absolute cvc5 path**
(`tests/implies.rs:33-36`, `tests/schema_coverage.rs:36-38`) — a reproducibility caveat we should
note if we cite their pass/fail status.

### 2.7 `runtime_parity`: the differential-testing harness

`crates/openshell-prover/tests/runtime_parity.rs` is the most methodologically interesting artefact
in the crate and the closest analogue to our differential-oracle design. It embeds the supervisor's
real Rego policy via `include_str!("../../openshell-supervisor-network/data/sandbox-policy.rego")`
(lines 13-14; the file exists at 38 578 bytes), instantiates `regorus::Engine` with the policy data
plus a synthetic `runtime.require_binary_identity` flag (`26-40`), and registers **two native
built-ins the real runtime provides** — `openshell.endpoint_path_matches` backed by
`openshell_core::endpoint_path::matches` (`41-52`) and `openshell.selected_l7_protocol` backed by
`openshell_core::endpoint_path::select_most_specific` (`53-85`).

The core harness `assert_runtime_path_expansion_replays` (`160-208`) performs a four-way
cross-check: (i) the runtime *allows* the request under the candidate; (ii) the runtime *denies* it
under the boundary; (iii) the BC-prover returns `Exceeds`; and (iv) the prover's **own decoded
counterexample**, re-fed as a Rego input, reproduces allow-under-candidate and deny-under-boundary.
Eleven scenarios are covered, including single-star separator crossing (`213`), subtree-prefix
inclusion (`222`), scoped denies (`231`), zero-directory recursive globs (`310`), ASCII wildcards
matching Unicode runtime paths (`372`), intra-label host wildcards matching an empty suffix (`453`),
ancestor identity applied to denies (`513`), an inspected endpoint restricting an overlapping L4
grant (`563`), and methods longer than 64 bytes (`618`).

**This is differential testing against a userspace policy engine, not kernel validation.** It is
strong evidence of model/runtime parity *for the L7 proxy* and is a good template for the
engineering of our own oracle; it says nothing about kernel filesystem semantics.

---

## 3. Exact Verification Scope, Soundness Assumptions, and Non-Modelled Layers

### 3.1 Properties actually verified

**Label convention.** The rows below are numbered `OS-P1`…`OS-P11` and name *only* properties decided
by OpenShell's own analyses. The unprefixed labels `P1`–`P3` are reserved throughout this project's
formal-semantics documents for our own properties — policy exclusions, reachable judgments, and
persistent values over filesystem decisions — and the two schemes are unrelated. `OS-P2`, for
instance, is a proposal-risk *network* query, whereas our `P2` is a reachable-judgment property over
filesystem decisions.

| # | Property | Component | Evidence |
|---|---|---|---|
| OS-P1 | A reachable path exists to a host in `169.254.0.0/16` / `fe80::/10`, or to `metadata.google.internal` | PR-prover | `queries.rs:50-67, 104-118`; `finding.rs:32` |
| OS-P2 | An `bypasses_l7` binary reaches a host with a credential in scope | PR-prover | `queries.rs:126-142`; `registry.rs:117-119` |
| OS-P3 | A binary gains credentialed reach to a `(host, port)` | PR-prover | `queries.rs:148-160` |
| OS-P4 | A new HTTP method is allowed on an already-credentialed `(binary, host, port)` | PR-prover | `queries.rs:162-181`; `policy.rs:118-146` |
| OS-P5 | Candidate L4 + REST network authority ⊆ boundary's, universally over the action domain | BC-prover | `containment.rs:537-543, 848-870` |
| OS-P6 | Candidate `allowed_ips` / implicit address modes ⊆ boundary's, over a 128-bit address space | BC-prover | `containment/ip.rs:233-314` |
| OS-P7 | Candidate does not escalate `process.run_as_user` / `run_as_group` to root from a non-root boundary | BC-prover | `containment/execution.rs:52-80` |
| OS-P8 | Candidate does not downgrade a boundary `landlock.compatibility: hard_requirement` to `best_effort` | BC-prover | `containment/execution.rs:81-96` |
| OS-P9 | Candidate filesystem paths are *string-identical* to boundary paths (or boundary grants `/`) | BC-prover | `containment.rs:1424-1478` |
| OS-P10 | Cedar: every request `narrower` permits, `wider` permits, over all schema request environments | Cedar-SymCC | `crates/openshell-policy-cedar-analysis/src/lib.rs:144-206, 258-282` |
| OS-P11 | Every Cedar schema construct compiles and is decidable; a real widening is detected | Cedar-SymCC | `tests/schema_coverage.rs:34-52` |

### 3.2 Soundness assumptions, stated and implied

**A1 — Same image, same identity resolution, same execution environment.** Stated verbatim:
*"Configuration containment, assuming the same image identity resolution and execution environment."*
(`containment/execution.rs:4-5`). Whenever this assumption is load-bearing, the engine declines
rather than assumes: unknown process identities (`execution.rs:12-29`), `run_as_user` changes among
non-root identities (`execution.rs:72-79`), binary symlink ambiguity in either direction
(`containment.rs:434-440, 456-462`), and unresolved image workdirs (`containment.rs:1261-1293`) all
yield `Unsupported`.

**A2 — Enforcement is assumed, not attested.** Both the module docstring
(`execution.rs:5`) and the CLI README (`crates/openshell-prover-cli/README.md:39-40`) state that a
passing check compares *configuration* and does not attest that a running sandbox installed its
restrictions. The PR-prover README says the same from the other side: *"The prover analyzes the
policy as written; it doesn't observe the proxy's actual decisions."*
(`crates/openshell-prover/README.md:150-152`).

**A3 — No DNS resolution.** `is_link_local` returns `false` for any non-IP-literal string, with the
reason given explicitly: *"We don't perform DNS resolution at validation time; the model evaluates
the policy as written."* (`queries.rs:44-56`). The BC-prover universally quantifies over DNS answers
instead (`containment/ip.rs:4-5`).

**A4 — Credentials are host-coarse, presence-only.** *"v1 captures presence only (host-coarse); no
scope modeling."* (`crates/openshell-prover/README.md:162-164`). `CredentialSet` is consulted only
through `credentials_for_host(...).is_empty()` (`queries.rs:99`); scopes, `injected_via`, and the
API-capability registry are parsed but play no part in any Z3 query.

**A5 — Non-ASCII network literals are out of model.** Any non-ASCII byte or embedded NUL in a
network binary selector, endpoint host/path, or REST allow/deny method/path yields
`unsupported_policy_shape` (`containment.rs:1924-1932`, applied at `1552-1568, 1582-1597,
1738-1780`). ASCII wildcards are nevertheless modelled over the runtime match language and can match
non-ASCII runtime values (`crates/openshell-prover/README.md:22-30`;
`tests/runtime_parity.rs:372`).

**A6 — Request paths are pre-canonicalised.** The action domain forbids `//`, `/./`, `/../`, `;`,
`?`, `#` and dot-segment endings in `action.path` (`containment.rs:833-844`). Any adversary able to
present a non-canonical path to the proxy is outside the modelled domain by construction.

**A7 — The Z3 context is thread-local and params are per-invocation.** `CheckOptions` *"never modify
Z3 global parameters"* (`containment.rs:134`), and every entry point initialises the thread-local
context (`model.rs:298-300`, `containment.rs:800`).

**A8 — Solver non-answers are never successes.** `Unsat`-or-`Unknown` base models are errors in the
PR-prover (`model.rs:274-280`); `Unknown` is `Inconclusive` in the BC-prover
(`containment.rs:567-577`); an undecodable witness is `invalid_witness`
(`containment.rs:581-589`); cvc5 unavailability is `Unavailable` (`cedar-analysis/src/lib.rs:69-72`).

### 3.3 What lies strictly outside the formal model

The following are the questions our reviewers will ask. Each answer is a *negative* result
established by reading the code, and each is citable.

**(a) Mutable POSIX filesystem operations — `rename`, `unlink`, `symlink`, `link`, `creat`,
`mkdir`, `truncate`, `chmod`: NOT MODELLED, in any of the three analyses.**

* PR-prover: `FilesystemPolicy` exists in the projected model (`policy.rs:164-194`) and is used only
  by `readable_paths()`; `ReachabilityModel::build` never touches it (`model.rs:87-93`), and
  `check_credential_safety` states the omission as a design decision — *"We deliberately do NOT gate
  on `filesystem_policy.readable_paths()` being non-empty"* (`queries.rs:72-74`).
* BC-prover: the only filesystem predicate is string equality or a boundary `/`
  (`containment.rs:1474-1478`). `FilesystemAccess` is a closed two-element enum, `Read` and `Write`
  (`containment.rs:235-239`), and the README confirms adding a mode is a **breaking API change**
  (`crates/openshell-prover/README.md:62-65`). There is no operation sort at all — no rename, no
  unlink, no link.
* Cedar-SymCC: two actions, `ReadFile` and `WriteFile`, both with empty context
  (`sandbox.cedarschema:43-55`). The hierarchy entity carries no attributes (line 19).

**(b) Non-existent setup-time targets: NOT MODELLED by the prover; silently *skipped* by the
enforcer.** The prover has no notion of path existence. The enforcer resolves it at setup time with
behaviour that differs by mode and is invisible to the prover — see §4(d). This is a textbook
model/implementation gap: a policy that is `Within` a boundary can lower to a materially different
ruleset depending on which paths happen to exist in the image.

**(c) Mount-namespace interactions: NOT MODELLED.** The word does not appear in the containment
model. The actual sandbox performs overlayfs construction, recursive bind mounts, and a `chroot`
in `crates/openshell-sandbox/src/vm_init.rs` — `mount_initial_fs` (line 98), `/dev/vdb → /overlay`
(114-121), `/ → /lower` bind (145-146), `overlay → /newroot` with
`lowerdir=…,upperdir=/overlay/upper,workdir=/overlay/work` (181-192), `/lower →
/newroot/.openshell-bootstrap` bind (194-198), per-path binds of `/proc /sys /tmp /dev /run`
(208-211), `devpts`/`tmpfs`/`cgroup2` sub-mounts (212-220), virtiofs shares (242), and finally
`chroot` + `chdir("/")` in the spawned child (`vm_init.rs:346-349`). None of this is an input to any
prover.

**(d) Cross-backend SBPL ↔ bwrap ↔ Landlock parity: NOT MODELLED, and structurally cannot be.**
OpenShell's authored schema has no backend dimension at all. The single backend-aware authored field
in the entire policy document is `landlock.compatibility`
(`crates/openshell-policy-schema/src/lib.rs:229-234`). There is no SBPL emitter and no bwrap
emitter in the verification crates to compare against.

**(e) Does `openshell-prover` verify the correctness of `landlock.rs` rule lowering? NO.** The
`landlock` coverage domain is advertised in every result envelope
(`containment.rs:222-228`; CLI assertion `tests/cli.rs:80-86`) yet decides exactly one proposition:
boundary-`hard_requirement` ∧ ¬candidate-`hard_requirement` ⇒ `Exceeds`
(`containment/execution.rs:81-96`). It does not read `read_only`/`read_write` in the Landlock sense,
does not model `handled_access_fs`, does not model `PathBeneath`, does not model ABI negotiation,
and by its own docstring *"does not attest successful Landlock installation"*
(`containment/execution.rs:5`). **The advertised `landlock` domain is a compatibility-flag monotonicity
check, not a rule-lowering verification.** This is the single most important scoping fact in this
document, and the one most at risk of being misread by a reviewer who sees `landlock` in the
coverage list.

**(f) Further non-modelled authority (fail-closed, enumerated).** The BC-prover refuses rather than
approximates: network middlewares (`containment.rs:1524-1528`); any protocol other than L4-TCP and
REST — `websocket`, `graphql`, `sql`, `json-rpc`, `mcp` (`containment.rs:1699-1711`); TLS settings,
`allow_encoded_slash`, websocket/request-body credential rewriting, uninspected credentials
(`containment.rs:1626-1647`); persisted GraphQL queries and body limits (`1655-1666`); credential
signing/binding (`1668-1680`); JSON-RPC (`1682-1690`) and MCP (`1692-1697`) endpoint blocks;
REST without `enforcement: enforce` (`1733-1737`); endpoints mixing `access` with explicit `rules`
or supplying neither (`1738-1745`); L4 endpoints carrying REST controls (`1713-1730`);
glob metacharacters `? [ ] { } \` (`2107-2111`); hosts equal to `*`/`**`, hosts with whitespace,
empty labels, partial intra-label globs after the first label, or `**` inside a non-`**` label
(`2113-2142`); and cross-protocol L4/REST authority overlap on the same `(host, port)`
(`1864-1922`).

### 3.4 Summary judgement

OpenShell's verification stack is **sound within a narrow, explicitly declared, and
machine-readable scope**, and its engineering discipline around fail-closed behaviour, witness
validation, and API extensibility is genuinely strong related work. It verifies *network* authority
containment well. It verifies *filesystem* authority containment only under string identity, and it
verifies *Landlock lowering* not at all. Our contribution lives precisely in the two gaps OpenShell
names and declines.

---

## 4. Landlock Rule-Lowering Semantics in `crates/openshell-sandbox/src/sandbox/linux/landlock.rs`

File length 2 032 lines; production code occupies lines 1-985, with `#[cfg(test)] mod tests` from
line 986 onward (plus a single `#[cfg(test)] use landlock::PathFd;` at line 7). Dependencies:
`landlock = "0.4"` resolving to 0.4.4, `seccompiler = "0.5"` resolving to 0.5.0
(`crates/openshell-sandbox/Cargo.toml:75-76`; `Cargo.lock:3708-3711, 7481-7484`).

**Dependency-level caveat, stated once.** The exact bit expansion of `AccessFs::from_all`,
`AccessFs::from_read`, and `AccessFs::from_file`, and the precise downgrade behaviour of
`CompatLevel::BestEffort`, are internal to landlock-rs 0.4.4. That crate's source is **not vendored
in this checkout and was not available locally**, so this document does not assert those expansions
as verified facts. Every claim below is about what OpenShell's own code *requests*; the mapping from
request to `LANDLOCK_ACCESS_FS_*` bits must be re-verified against landlock-rs 0.4.4 and the kernel
UAPI headers before it enters a formal model. This is flagged again in §5 as **D1–D3**.

### (a) ABI detection, supported range, and compatibility fallback

**Probe.** `probe_availability()` (`landlock.rs:62-74`) calls `crate::linux::landlock::abi_version()`,
which issues `landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION=1)` directly via
`libc::syscall` (`crates/openshell-sandbox/src/linux/landlock.rs:9, 13-29`) — no ruleset is created
and no process state changes (`landlock.rs:60-61`). Errno classification
(`landlock.rs:67-72`):

| errno | `LandlockAvailability` variant | Rendered reason (`landlock.rs:37-54`) |
|---|---|---|
| — (success) | `Available { abi }` | `available (ABI v{abi})` |
| `ENOSYS` | `NotImplemented` | kernel lacks `CONFIG_SECURITY_LANDLOCK` |
| `EOPNOTSUPP` | `NotEnabled` | built in but not in the active LSM list |
| `EPERM` | `Blocked` | container seccomp profile denies Landlock syscalls |
| other | `Unknown(errno)` | `unexpected probe error (errno N)` |

**Required floor.** `const REQUIRED_ABI: i32 = 3` (`landlock.rs:78`), justified as *"ABI v3,
introduced in Linux 6.2, adds pathname truncation."* (`landlock.rs:76-78`). `check_abi` accepts only
`Available { abi } if abi >= 3` and otherwise errors naming both required and detected ABI
(`landlock.rs:80-87`); `require_abi()` is the public probe-and-fail wrapper (`landlock.rs:91-93`),
re-exported as `require_landlock_abi` (`mod.rs:14`) and called at
`crates/openshell-sandbox/src/main.rs:167`.

**The floor is *not* enforced by the optional-policy path itself.**
`prepare_with_path_open_mode` tests only `matches!(availability, Available { .. })`
(`landlock.rs:273-274`) — it never calls `check_abi`/`require_abi` — and then requests
`handle_access(AccessFs::from_all(ABI::V3))` regardless (`landlock.rs:341, 347`). On a v1/v2 kernel
the *requested* handled set therefore exceeds the *supported* set, and the outcome is decided
entirely by the crate's `CompatLevel` downgrade (dependency fact **D4**). In the production
capability-free launch this is masked, because `prepare_capability_free` builds the baseline first
and the baseline does call `require_abi()?` (`mod.rs:68`; `landlock.rs:150`). But `prepare` and
`prepare_current_user` are public and, called standalone, admit a sub-v3 kernel; `sandbox::linux::prepare`
itself has no production caller in this checkout (only `landlock.rs:1799, 1895` in tests), while the
production entry points are `prepare_capability_free` at `crates/openshell-sandbox/src/process.rs:84`
and `crates/openshell-sandbox/src/main.rs:325`.

**Supported ceiling: ABI v3, unconditionally.** A whole-crate grep for `ABI::` yields exactly three
production sites — the doc comment at `landlock.rs:76` and the two assignments `let abi = ABI::V3;`
at `landlock.rs:151` (capability-free baseline) and `landlock.rs:312` (optional policy). Every
remaining `ABI::` occurrence (`landlock.rs:1179-1232`) is inside the test module and uses `ABI::V2`.
There is **no `AccessNet`, no `Scope`, no `IoctlDev`, and no `Refer`/`Truncate` identifier anywhere
in `crates/openshell-sandbox/src/`**. Consequences:

* ABI v4 (TCP bind/connect network rights), v5 (`ioctl_dev`), and v6 (abstract-UNIX-socket and
  signal scoping) rights are **never requested**, even on kernels that support them. Landlock is
  used as a *filesystem-only* mechanism here; network confinement is the proxy's job and
  `AF_INET`/`AF_INET6` socket creation is gated by seccomp instead (`seccomp.rs:110-116`).
* The requested handled-access set is therefore **fixed at the ABI-v3 filesystem right set** and does
  not vary with the running kernel's ABI.

**Compatibility fallback.** Two distinct mechanisms, easily conflated:

1. **Authored policy mode** (`LandlockCompatibility::{BestEffort, HardRequirement}`, default
   `BestEffort` — `crates/openshell-policy-schema/src/lib.rs:221-234`). Mapped to the crate's
   `CompatLevel` by `compat_level` (`landlock.rs:979-984`) and applied via `set_compatibility`
   (`landlock.rs:346`).
2. **Hard-coded baseline mode.** The capability-free self-protection baseline always uses
   `CompatLevel::HardRequirement` regardless of policy (`landlock.rs:154`), with the comment
   *"Never silently downgrade this ABI requirement."* (`landlock.rs:148-149`), and calls
   `require_abi()?` itself (`landlock.rs:150`).

**Unavailability handling in the optional-policy path** (`landlock.rs:271-306`): the kernel is probed
*before* any logging, specifically so that kernels without Landlock (gVisor's sentry returns
`ENOSYS`) do not produce misleading "Applying"/"Built" events (comment, `271-272`). If unavailable:
`BestEffort` emits a High-severity `landlock-unavailable` OCSF detection finding stating *"Running
WITHOUT filesystem restrictions"* and returns `Ok(None)` — **the sandbox starts unconfined**
(`landlock.rs:276-299`); `HardRequirement` returns a fatal error (`landlock.rs:300-304`).

### (b) `handled_access_fs` bitmask construction

Two construction sites, both pinned to ABI v3:

| Site | Handled set (`handle_access`) | Compatibility | Lines |
|---|---|---|---|
| Capability-free baseline | `AccessFs::from_all(ABI::V3)` | `CompatLevel::HardRequirement` | `landlock.rs:151-158` |
| Optional policy ruleset | `AccessFs::from_all(ABI::V3)` | `compat_level(policy.landlock.compatibility)` | `landlock.rs:312, 341, 344-348` |

Per-rule *allowed* sets are then derived from the same ABI:

| Rule class | Requested allowed set | Lines |
|---|---|---|
| `read_only` paths | `AccessFs::from_read(ABI::V3)` | `landlock.rs:342, 352` |
| `read_write` paths | `AccessFs::from_all(ABI::V3)` | `landlock.rs:341, 360` |
| Baseline root entries | `AccessFs::from_all(ABI::V3)` | `landlock.rs:152, 167` |

Because `handled_access_fs` is the *same* `from_all(V3)` set in both rulesets while per-rule grants
differ, the ruleset is a strict allow-list over the full v3 filesystem right space: any right in
`from_all(V3)` not granted on a covering `PathBeneath` rule is denied. The comment at
`landlock.rs:309-311` makes the intent explicit — *"Read-only policy must also deny pathname
truncation"* — which is precisely why V3 (truncation) rather than V1/V2 is the floor.

### (c) `PathBeneath` rule compilation and downward inheritance

Rules are added as `PathBeneath::new(fd, allowed)` — a *directory-hierarchy* rule, so a grant on a
directory inode propagates downward to the whole subtree (`landlock.rs:168, 355, 363`). Three
compilation loops:

1. **Baseline** (`landlock.rs:163-170`): iterates the lazy root-entry iterator, counts usable
   entries, tailors the access mask per descriptor, and adds one rule each. The iterator is consumed
   lazily *on purpose*: *"Images can contain thousands of root entries while the boundary has a
   1,024-FD limit."* (`landlock.rs:160-162`) — each descriptor is added and dropped before the next
   is opened. Zero usable root entries is a fatal error (`landlock.rs:171-175`).
2. **Read-only** (`landlock.rs:351-357`): mask `from_read(V3)`, tailored, `debug!` logged.
3. **Read-write** (`landlock.rs:359-365`): mask `from_all(V3)`, tailored, `debug!` logged.

**Per-inode mask tailoring.** `access_for_path_fd` (`landlock.rs:753-768`) `fstat`s the *already-open*
descriptor and narrows the requested mask for non-directories:

```
match FileType::from_raw_mode(st_mode) {
    Directory => requested_access,                       // landlock.rs:765
    _         => requested_access & AccessFs::from_file(abi),  // landlock.rs:766
}
```

The rationale is both correctness and security: directory-only rights such as `ReadDir` are invalid
for regular files and device nodes under `HardRequirement`, and classifying through *the same
`PathFd` used by the rule* avoids a pathname TOCTOU race (`landlock.rs:753-757`). Tests pin the three
classes — directory access preserved (`landlock.rs:1183`), regular file narrowed (`1194`), character
device narrowed (`1205`), and a symlink classified by its *target* when opened without `NOFOLLOW`
(`1220-1232`).

**Baseline hierarchy construction.** Landlock is allow-list only, so granting `/` would also grant
the driver-owned `/.openshell` subtree; the baseline instead enumerates the root's children and
omits that one hierarchy (`landlock.rs:137-142`, impl `182-247`). The enumeration is hardened:

* The root is pinned once as `O_PATH|O_DIRECTORY|O_CLOEXEC` and all children are opened `openat`
  relative to that pinned fd (`landlock.rs:190-195, 227-232`).
* `/.openshell` is validated *eagerly and independently*: when present it must be a real directory,
  opened `O_PATH|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC`; `ENOENT` is tolerated (pre-bootstrap
  qualification), any other error is fatal — *"private sandbox root must be a real directory"*
  (`landlock.rs:196-214`). That descriptor backs only this check and is dropped before per-entry
  descriptors open (comment, `199-202`).
* Exclusion during enumeration is by **name** (`entry.file_name() == ".openshell"`,
  `landlock.rs:220-222`) **plus `O_NOFOLLOW`** (`landlock.rs:230`).
* Entries are sorted by path for determinism (`landlock.rs:225`).
* Each child is opened `O_PATH|O_NOFOLLOW|O_CLOEXEC`, so *"O_PATH|O_NOFOLLOW opens a symlink itself,
  never its target. A root alias to `/` or `/.openshell` therefore cannot broaden the allowlist."*
  (`landlock.rs:225-227`). `ENOENT`/`EACCES` entries are skipped (`landlock.rs:235`), and any
  descriptor that `fstat`s as a symlink is dropped from the baseline entirely
  (`landlock.rs:237-243`).

Tests pin the aliasing defences: a root alias symlink (`landlock.rs:1034-1035`), a public→private
alias (`1059`), and both together (`1122-1123`).

### (d) Non-existent paths at setup time

This is the sharpest model/implementation divergence in the whole pipeline, and the behaviour is
**three-way, keyed on `(PathOpenMode, LandlockCompatibility, errno)`** (`try_open_path`,
`landlock.rs:886-963`):

| `PathOpenMode` | Compatibility | `ENOENT` (not found) | Other I/O error | `UnsafeSymlink` |
|---|---|---|---|---|
| `CurrentUser` | either | **Skipped**, `debug!` only (`900-906`) | **Skipped**, `already-denied` OCSF state change (`907-919`) | **Fatal, always** (`893-896`) |
| `Privileged` | `BestEffort` | **Skipped**, `debug!` only (`933-939`) | **Skipped**, Medium-severity `degraded` OCSF (`940-950`) | **Fatal, always** (`893-896`) |
| `Privileged` | `HardRequirement` | **Fatal** (`954-960`) | **Fatal** (`954-960`) | **Fatal** (`893-896`) |

Key observations for the model:

* **Skipping is silent at the policy level.** A skipped `read_only`/`read_write` entry contributes
  *no* `PathBeneath` rule. Because the ruleset is an allow-list, a skipped path is *denied*, not
  granted — fail-closed with respect to the workload, but **the enforced ruleset no longer equals
  the denotation of the authored policy**. Upstream names the expected cause: *"NotFound is expected
  for stale baseline paths (e.g. `/app` baked into the server-stored policy but absent in this
  container image)"* (`landlock.rs:923-926`).
* `PathOpenMode::CurrentUser` *always* omits inaccessible paths, because paths the workload UID
  cannot open are already unavailable to it (`landlock.rs:124-130, 900-920`). `prepare()` with
  `Privileged` mode explicitly *does not* always omit them (`landlock.rs:112-117`).
* **Mutable-symlink traversal is fatal in every mode**, ahead of the compatibility branch
  (`landlock.rs:880-882, 891-896`), and path admission is deliberately sequenced before the
  best-effort ruleset fallback: *"an unsafe policy anchor must never reach the best-effort ruleset
  fallback"* (`landlock.rs:327-330`). A test asserts rejection in **every** compatibility mode
  (`landlock.rs:1290`).
* **Total skip is fatal.** If every configured path fails to open, the pipeline refuses to continue:
  *"Landlock ruleset has zero valid paths — all N path(s) failed to open. Refusing to continue
  without filesystem restrictions."* (`landlock.rs:331-338`).
* **Empty policy is a no-op.** If `read_only` and `read_write` are both empty after workdir
  injection, `prepare_with_path_open_mode` returns `Ok(None)` and **no Landlock ruleset exists at
  all** (`landlock.rs:265-267`); the caller flattens the `Option` into a `Vec`
  (`mod.rs:32-36, 48-52`). The parallel readiness logger reports `skipped: no paths configured`
  (`crates/openshell-sandbox/src/sandbox/linux/mod.rs:281-291`).
* **Error classification** is lossy and string-based: `NotFound`, `PermissionDenied`, then raw errno
  40/36/20 → `"too many symlink levels"` / `"path name too long"` / `"path component is not a
  directory"`, else `"unexpected error"` (`landlock.rs:966-978`).

**Workdir injection** happens *before* the emptiness check and before path opening: when
`include_workdir` is set and a workdir string is supplied, the workdir is appended to `read_write`
unless already present (`landlock.rs:253-263`). When no workdir string is supplied, nothing is
appended — and note that the prover models the unresolved case as the symbolic literal
`<OCI_WORKDIR>` instead (`crates/openshell-prover/src/policy.rs:171-193`;
`crates/openshell-prover/src/containment.rs:35`), so prover and enforcer treat an unresolved workdir
*differently by construction*.

### (e) Symlink resolution and path canonicalisation before opening path fds

`open_policy_path` (`landlock.rs:811-861`) is a hand-written, descriptor-pinned resolver whose
stated contract is *"Resolve policy anchors through pinned descriptors, following only symlinks
beneath directories the workload cannot modify. This preserves immutable image aliases while
refusing mutable aliases at every path component."* (`landlock.rs:811-813`). Algorithm:

1. Reject non-absolute paths with `InvalidInput` — *"Landlock policy paths must be absolute"*
   (`landlock.rs:816-821`).
2. Decompose into components with `path_components` (`landlock.rs:801-809`): `RootDir` and `CurDir`
   are dropped, `ParentDir` is **preserved as a literal `".."`**, `Normal` kept. There is therefore
   **no lexical `..` collapsing** — `..` is resolved by the kernel through `openat`, against the
   real directory tree. (The BC-prover, by contrast, *rejects* `..` at parse time —
   `containment.rs:126-130` — so the two layers disagree on whether `..` is expressible.)
3. Open `/` as `O_PATH|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` and compute the initial
   `mutable_ancestor` flag (`landlock.rs:822-824`).
4. Walk components with `openat(directory, component, O_PATH|O_NOFOLLOW|O_CLOEXEC)`
   (`landlock.rs:827-828`) and dispatch on `fstat` file type (`landlock.rs:829-859`):
   * **Symlink** → if `mutable_ancestor` is set, return `UnsafeSymlink` (`landlock.rs:830-835`). The
     justification is a genuine attack: *"A non-writable immediate parent is insufficient: an
     ancestor may allow renaming that parent or replacing its entire tree."*
     (`landlock.rs:831-832`). Otherwise increment the counter, fail with `ELOOP` above **40**
     symlinks (`landlock.rs:836-839`), and read the target with an **empty-path `readlinkat` on the
     opened link** so the read cannot race a replaced directory entry; magic links are never opened
     (`landlock.rs:840-844`). An absolute target restarts from a freshly opened `/` and **OR-s in**
     that root's mutability (`landlock.rs:845-848`); the target's components are *prepended* to the
     pending queue (`landlock.rs:849-851`).
   * **Directory** → OR in `workload_can_modify_directory(&fd)` and descend
     (`landlock.rs:853-856`). The flag is **monotonically sticky**: once any ancestor on the
     resolution path is workload-modifiable, every subsequent symlink is refused.
   * **Anything else** → accepted only as the final component, else `ENOTDIR`
     (`landlock.rs:857-858`).

`workload_can_modify_directory` (`landlock.rs:783-798`) is deliberately conservative: ownership by
the effective UID counts as mutable *even without current write permission*, because *"owners can
chmod"* (`landlock.rs:784`); otherwise it reports mutable unless `accessat(dir, ".", W_OK, EACCESS)`
returns `EACCES` or `EROFS` — so a read-only image mount is immutable and **any unrecognised
access-check failure is treated as mutable** (`landlock.rs:785-797`).

Tests pin the hard cases: mutable symlink rejected in every compatibility mode (`landlock.rs:1290`),
mutable *ancestor* symlink rejected (`1306-1315`), a `/`-targeted workspace alias rejected
(`1342-1351`), an immutable-directory alias accepted while a mutable one is refused
(`1374-1410`), and a privilege-dropped probe at uid/gid 65534 exercising the unprivileged path
(`1387-1390`).

**Canonicalisation summary for the model.** OpenShell performs **no textual canonicalisation** of
policy paths before opening them — no `realpath`, no `..` folding, no symlink flattening. Resolution
is entirely kernel-mediated through pinned descriptors, with a *mutability-based admission policy*
layered on top. The path string that appears in the policy is retained verbatim for logging
(`landlock.rs:871-872`) while the *authority* is attached to the resolved inode.

### (f) `LANDLOCK_ACCESS_FS_REFER`: cross-directory rename and hardlink monotonicity

**Finding: there is no explicit `REFER` handling anywhere in OpenShell.** A whole-crate grep for
`Refer`, `REFER`, and `refer_` over `crates/**/*.rs` returns no Landlock-related hit (the only
matches are `MAX_RESTORE_REFERENCE_BYTES` in `openshell-sandbox-backend/src/runtime.rs`). The
identifier `AccessFs::Refer` never appears; neither does `AccessFs::Truncate`.

Consequently, whatever `REFER` behaviour the sandbox has is an *emergent property of three
decisions*, each citable:

1. `handled_access_fs` is `AccessFs::from_all(ABI::V3)` (`landlock.rs:152, 341`). ABI v2 introduced
   `LANDLOCK_ACCESS_FS_REFER`; if `from_all(V3)` is the full v3 right set, `REFER` is **handled**,
   which activates the kernel's rename/link restriction semantics — including the rule that, with
   `REFER` handled, cross-hierarchy `rename(2)`/`link(2)` is denied unless *both* source and
   destination hierarchies grant `REFER` and the destination's access rights are not a strict
   superset. **This expansion is the unverified dependency fact D1 in §5 and must be confirmed
   against landlock-rs 0.4.4 and the kernel UAPI before it is encoded.**
2. `read_only` rules request `from_read(ABI::V3)` (`landlock.rs:342, 352`). If `from_read` excludes
   `REFER` (as its name implies), then read-only hierarchies are `REFER`-denied and **no rename or
   hardlink may cross into or out of them**, while `read_write` hierarchies (granted `from_all`)
   presumably may. Cross-directory moves between two distinct `read_write` anchors would then be
   permitted subject to the kernel's monotonicity rule, while any move touching a `read_only` anchor
   is denied. **Unverified dependency fact D2.**
3. `access_for_path_fd` intersects non-directory descriptors with `from_file(ABI::V3)`
   (`landlock.rs:766`). `REFER` is a directory-scoped right, so a `read_write` policy entry that
   happens to point at a *regular file* loses it. **Unverified dependency fact D3.**

The security consequence that *is* fully grounded in OpenShell's own code: cross-directory rename is
also attacked at the *setup* layer rather than the enforcement layer. The resolver's mutable-ancestor
rule exists specifically because *"an ancestor may allow renaming that parent or replacing its entire
tree"* (`landlock.rs:831-832`), and the seccomp layer removes the mount-based escapes that would
otherwise re-plumb the namespace underneath a `PathBeneath` rule (§4(g)). OpenShell therefore relies
on a **three-layer composition** — setup-time resolution admission, kernel `REFER` semantics, and
seccomp mount denial — none of which is captured by the prover, and whose *composition* is exactly
the proof obligation our work discharges.

### (g) Interaction with mount setup, overlays, seccomp, and privilege dropping

**Composition order (capability-free launch, the production path).**

*Parent side, pre-`fork`:*
`prepare_capability_free` (`mod.rs:64-73`) builds, in order, (1) the mandatory
`prepare_capability_free_baseline()` — always `HardRequirement` — then (2) the optional
`prepare_current_user(policy, workdir)` user ruleset, then (3) both seccomp filters via
`seccomp::prepare(policy)`. The rulesets are stored as a `Vec` with the baseline first
(`mod.rs:71-72`). Applying the user ruleset *after* the baseline **intersects** the two policies: it
can narrow the baseline but can never make `/.openshell` visible (`mod.rs:56-62`). The caller adds
runtime read-only paths (e.g. CA material) into the policy before preparing
(`crates/openshell-sandbox/src/process.rs:78-100`). All path opening and BPF compilation happen
parent-side so the child only installs (`mod.rs:25-29`, `seccomp.rs:76-94`).

*Child side, post-`fork`/pre-`exec*` (`crates/openshell-sandbox/src/process.rs:658-676`):
`setsid`/`set_controlling_tty` or `setpgid` → `harden_child_process()` → `child_install.enforce()`.
`harden_child_process` sets `RLIMIT_CORE` to 0 and marks the process non-dumpable
(`crates/openshell-sandbox/src/process.rs:339-360`). `ChildSandboxInstall::enforce` delegates to
`enforce_capability_free` (`mod.rs:157-162`), which performs:

1. For each prepared ruleset in order (**baseline, then user**): `landlock::enforce(ruleset)`, i.e.
   `restrict_self()` (`mod.rs:110-115`; `landlock.rs:472-478, 534-549`). A `Degraded` outcome is
   written to the report pipe as one fixed-size record (`mod.rs:113`).
2. `child_hardening.install()` — the sandbox-TGID self-protection seccomp filter (`mod.rs:116`).
3. `prepared.seccomp.install()` — `PR_SET_NO_NEW_PRIVS`, then the compatibility filter, then the
   main filter (`mod.rs:117`; `seccomp.rs:104-107, 211-218`).

The ordering is declared **mandatory**: *"Landlock precedes sandbox-TGID self-protection. The
ordinary workload filter is installed last. The final filter blocks any later seccomp installation,
so this order is mandatory for capability-free children."* (`mod.rs:92-96`). Because the main filter
blocks `seccomp(SECCOMP_SET_MODE_FILTER)` (`seccomp.rs:326-335`), installing it earlier would
prevent the remaining installs.

**Seccomp as Landlock's structural complement.** The main workload filter is default-allow with
targeted blocks (`seccomp.rs:6-17`). The mount-family blocks exist *explicitly* to protect Landlock:
*"Filesystem mount could subvert Landlock or overlay writable paths."* (`seccomp.rs:278-279`),
followed by the new mount API — *"New mount API syscalls (Linux 5.2+) bypass the SYS_mount block
entirely"* (`seccomp.rs:280`) — covering `mount`, `fsopen`, `fsconfig`, `fsmount`, `fspick`,
`move_mount`, `open_tree`, plus `setns`, `umount2`, `pivot_root`
(`seccomp.rs:279-292`). `unshare`/`clone` with `CLONE_NEWUSER` are blocked by masked-argument rules
(`seccomp.rs:309-324`) and `clone3` is blocked with `ENOSYS` by a separate compatibility filter,
because seccomp BPF cannot dereference `struct clone_args *` (`seccomp.rs:186-196` docstring,
rules at `199-200`). Fileless execution (`memfd_create`, `execveat+AT_EMPTY_PATH`), `ptrace`, `bpf`,
`process_vm_readv/writev`, `pidfd_getfd/send_signal`, `io_uring_setup`, `userfaultfd`, and
`perf_event_open` are blocked unconditionally (`seccomp.rs:258-297, 301-307`). Socket families are
allow-listed to `AF_UNIX`, `AF_NETLINK`, plus `AF_INET`/`AF_INET6` only when the policy's network
mode is `Proxy` or `Allow` (`seccomp.rs:88-94, 110-116`). A separate supervisor prelude filter drops
the privileged escape primitives from the long-lived supervisor after bootstrap
(`seccomp.rs:68-74, 130-156`).

**Mount and overlay setup is a separate, earlier, un-modelled phase.** `vm_init.rs` establishes the
writable overlay root, bind mounts, pseudo-filesystems, hostname/hosts, loopback, resolver config,
and virtiofs shares, then launches the sandbox child with `chroot` + `chdir("/")`
(`vm_init.rs:96-272, 321-326, 346-349`). The Landlock path fds are opened *after* this namespace exists and
therefore pin inodes **in the post-overlay, post-chroot view**. Neither the prover nor the Landlock
module takes the mount topology as an input.

**Privilege dropping.** `restrict_self()` requires no elevated privileges and restricts the calling
thread plus its future children (`landlock.rs:457-461`); the capability-free path opens path fds as
the workload UID via `prepare_current_user` (`landlock.rs:124-130`), so there is no privileged→
unprivileged gap between FD acquisition and enforcement. In the VM path, the guest init chowns and
chmods the state directory to the sandbox owner before spawning (`vm_init.rs:281-297`), and the
child execs under that identity. The seccomp install sets `PR_SET_NO_NEW_PRIVS` as an irreversible
precondition (`seccomp.rs:158-170`).

**Degradation reporting.** `restrict_self()` runs between `fork` and `exec`, where formatting,
boxing, and logging are forbidden (`landlock.rs:432-436`), so a best-effort failure crosses to the
parent as a bare errno through a CLOEXEC pipe: an 8-byte record consisting of the magic tag
`0x4C4C_4446` (`"LLDF"`) and an errno or the `i32::MIN` no-errno sentinel
(`landlock.rs:580-589`, drain decoder at `737-751`). `DegradedCause::NoErrno` exists specifically so
the sentinel is not conflated with a genuine `EINVAL` — the crate's own `Errno` helper defaults
unknown chains to `EINVAL` and is *deliberately avoided* (`landlock.rs:552-578`). A
`HardRequirement` failure is converted to an errno-based `io::Error` because std's `pre_exec` pipe
transports only a raw errno (`landlock.rs:480-494`). Fresh (non-forked) callers use `enforce_fresh`,
which can format the full error chain and emits the shared `landlock-enforce-failed` finding
(`landlock.rs:496-515`; emitter at
`crates/openshell-sandbox/src/sandbox/linux/mod.rs:218-251`). The child-side `LandlockReportFd` is a
non-optional newtype parameter precisely so an unplumbed spawn site is a **compile error, not a
silently dropped report** (`landlock.rs:653-659`).

---

## 5. Modelling Takeaways for Formal Semantics and Z3 Encoding

This section is the hand-off artefact. Each row is a fact our encoding must reproduce (or a scope
boundary it must respect), with the citation that grounds it. **Rows prefixed `D` are unverified
dependency-level facts** that must be confirmed against landlock-rs 0.4.4 and the kernel UAPI before
encoding.

### 5.1 Landlock lowering quirks

| ID | Fact to encode | Citation |
|---|---|---|
| L1 | ABI floor is **3**; below that the baseline refuses to build | `landlock.rs:77, 80-87, 150` |
| L2 | ABI ceiling is **also 3**, hard-coded; v4/v5/v6 rights are never requested on any kernel | `landlock.rs:151, 312`; no other production `ABI::` site |
| L3 | Probe errno → availability map: `ENOSYS`→NotImplemented, `EOPNOTSUPP`→NotEnabled, `EPERM`→Blocked, else Unknown | `landlock.rs:62-74` |
| L4 | Probe is a bare `landlock_create_ruleset(NULL,0,1)`; creates no fd, mutates no state | `crates/openshell-sandbox/src/linux/landlock.rs:13-29`; `landlock.rs:60-61` |
| L5 | `handled_access_fs = from_all(V3)` for **both** rulesets; grants differ per rule, so unmatched rights are denied | `landlock.rs:151-155, 312, 341, 347` |
| L6 | `read_only` ⇒ `from_read(V3)`; `read_write` ⇒ `from_all(V3)`; baseline root entries ⇒ `from_all(V3)` | `landlock.rs:342, 352, 360, 152, 167` |
| L7 | Non-directory descriptors have their mask intersected with `from_file(V3)`, classified via `fstat` on the *rule's own fd* (TOCTOU-free) | `landlock.rs:753-768` |
| L8 | Rules are `PathBeneath` ⇒ grants inherit downward over the whole subtree | `landlock.rs:168, 355, 363` |
| L9 | Baseline enumerates root children and omits `/.openshell`; granting `/` is deliberately avoided | `landlock.rs:137-142, 220-222` |
| L10 | Baseline excludes any root child that `fstat`s as a symlink, and opens all children `O_PATH\|O_NOFOLLOW` relative to a pinned root fd | `landlock.rs:225-243` |
| L11 | `/.openshell`, when present, must be a real directory; `ENOENT` tolerated, other errors fatal | `landlock.rs:196-214` |
| L12 | Baseline root entries are path-sorted (deterministic rule order) and the iterator is lazy (≤1 live fd at a time, 1024-FD boundary limit) | `landlock.rs:160-162, 225` |
| L13 | Zero usable baseline root entries ⇒ fatal | `landlock.rs:171-175` |
| L14 | Both `read_only` and `read_write` empty (after workdir injection) ⇒ **no ruleset at all**, `Ok(None)` | `landlock.rs:265-267`; `mod.rs:32-36` |
| L15 | Workdir injected into `read_write` iff `include_workdir ∧ workdir.is_some()`, de-duplicated; no symbolic placeholder when absent | `landlock.rs:253-263` |
| L16 | **Non-existent path, `CurrentUser` mode** ⇒ silently skipped (`debug!` only) | `landlock.rs:900-906` |
| L17 | **Non-existent path, `Privileged` + `BestEffort`** ⇒ silently skipped (`debug!` only) | `landlock.rs:933-939` |
| L18 | **Non-existent path, `Privileged` + `HardRequirement`** ⇒ fatal | `landlock.rs:954-960` |
| L19 | **Other I/O error, `CurrentUser`** ⇒ skipped with `already-denied` OCSF state change | `landlock.rs:907-919` |
| L20 | **Other I/O error, `Privileged` + `BestEffort`** ⇒ skipped with Medium-severity `degraded` OCSF | `landlock.rs:940-950` |
| L21 | A skipped path contributes no rule ⇒ denied; the enforced ruleset is a **subset** of the authored policy's denotation | `landlock.rs:329-331, 871-872` (by allow-list construction) |
| L22 | All paths failing to open ⇒ fatal, never unconfined | `landlock.rs:331-338` |
| L23 | **Mutable-symlink traversal is fatal in every mode**, checked before the compatibility branch | `landlock.rs:880-882, 891-896, 327-330` |
| L24 | No textual canonicalisation: `..` is kept literal and resolved by the kernel; no `realpath`, no symlink flattening | `landlock.rs:801-809, 827-828` |
| L25 | Relative policy paths rejected with `InvalidInput` | `landlock.rs:815-821` |
| L26 | Symlink budget is **40**, then `ELOOP` | `landlock.rs:836-839` |
| L27 | Symlink target read via **empty-path `readlinkat` on the opened link** (race-free); magic links never opened | `landlock.rs:840-844` |
| L28 | Absolute symlink target restarts from a fresh `/` and **OR-s in** that root's mutability | `landlock.rs:845-848` |
| L29 | `mutable_ancestor` is **monotonically sticky** across the whole resolution walk | `landlock.rs:824, 847, 854` |
| L30 | Mutability test: effective-UID ownership ⇒ mutable (chmod reasoning); else mutable unless `accessat(W_OK\|EACCESS)` returns `EACCES`/`EROFS`; unknown failure ⇒ mutable | `landlock.rs:783-798` |
| L31 | Non-final non-directory component ⇒ `ENOTDIR`; final non-directory accepted | `landlock.rs:857-858` |
| L32 | Baseline compatibility is **always** `HardRequirement`, independent of authored policy | `landlock.rs:148-154` |
| L33 | Authored `compatibility` default is `BestEffort` | `crates/openshell-policy-schema/src/lib.rs:221-227` |
| L34 | Landlock unavailable + `BestEffort` ⇒ `Ok(None)`: **sandbox runs with no filesystem restrictions**, High-severity finding emitted | `landlock.rs:271-299` |
| L35 | Landlock unavailable + `HardRequirement` ⇒ fatal | `landlock.rs:300-304` |
| L36 | `restrict_self()` failure + `BestEffort` ⇒ `Degraded(cause)`, spawn continues unconfined for that ruleset | `landlock.rs:534-549`; `mod.rs:110-115` |
| L37 | Degradation crosses `fork` as an 8-byte record: tag `0x4C4C4446` + errno, with `i32::MIN` as the explicit no-errno sentinel | `landlock.rs:580-589, 737-751` |
| L38 | Enforcement order is **baseline ⇒ user ⇒ child-hardening seccomp ⇒ main seccomp**, and is mandatory | `mod.rs:92-96, 110-117` |
| L39 | Two rulesets compose by **intersection**; the user ruleset can narrow but never re-expose `/.openshell` | `mod.rs:56-62` |
| L40 | Path fds are opened **parent-side, pre-fork**, as the workload UID in the capability-free path | `landlock.rs:124-130`; `mod.rs:25-29, 64-73` |
| L41 | Mount-family syscalls are seccomp-blocked *explicitly to protect Landlock*, including the Linux-5.2+ mount API | `seccomp.rs:278-292` |
| L42 | `CLONE_NEWUSER` blocked via masked-arg rules on `unshare`/`clone`; `clone3` blocked with `ENOSYS` | `seccomp.rs:309-324, 186-196, 199-200` |
| L43 | Overlay/bind/chroot topology is established in a separate earlier phase; Landlock fds pin inodes in the post-chroot view | `vm_init.rs:96-272, 321-326, 346-349` |
| L44 | The ABI≥3 floor is enforced **only** by the baseline and by two explicit callers; `prepare_with_path_open_mode` checks availability but not version, then still requests v3 rights | `landlock.rs:273-274, 341, 347, 150`; `main.rs:167` |
| L45 | `sandbox::linux::prepare` (the `Privileged` variant) has no production caller in this checkout; production uses `prepare_capability_free` | `landlock.rs:1799, 1895` (tests); `process.rs:84`; `main.rs:325` |
| **D1** | **UNVERIFIED:** exact bit expansion of `AccessFs::from_all(ABI::V3)` — in particular whether it includes `REFER` (ABI v2) and `TRUNCATE` (ABI v3) | landlock-rs 0.4.4 source; kernel UAPI `linux/landlock.h` |
| **D2** | **UNVERIFIED:** exact expansion of `AccessFs::from_read(ABI::V3)` — determines whether `read_only` hierarchies are `REFER`-denied | landlock-rs 0.4.4 source |
| **D3** | **UNVERIFIED:** exact expansion of `AccessFs::from_file(ABI::V3)` — determines which rights survive the non-directory intersection at `landlock.rs:766` | landlock-rs 0.4.4 source |
| **D4** | **UNVERIFIED:** `CompatLevel::BestEffort` downgrade semantics — which requested rights the crate silently drops on an older kernel, and whether `handle_access` or `add_rule` is the downgrade point | landlock-rs 0.4.4 source |
| **D5** | **UNVERIFIED:** kernel `REFER` monotonicity rule as actually enforced on the target kernels (cross-hierarchy `rename`/`link` requires `REFER` on both sides and no strict-superset destination) — **must be probed, never assumed** | kernel probe required |

### 5.2 Prover scope facts

| ID | Fact | Citation |
|---|---|---|
| S1 | PR-prover Z3 variables are all **ground unit literals**; the only composite formula is `can_exfil_via_endpoint` | `model.rs:133-135, 156-183, 193-216, 262-270` |
| S2 | PR-prover never encodes `filesystem_policy`; the omission is deliberate and documented | `model.rs:87-93`; `queries.rs:72-74` |
| S3 | PR-prover findings are categorical, four categories, no severity grade | `finding.rs:28-33`; `queries.rs:6-12` |
| S4 | Unknown binaries fail **open** in the registry (`can_exfiltrate: true`, `can_construct_http: true`) ⇒ more findings, not fewer | `registry.rs:148-157` |
| S5 | `bypasses_l7` is true for `git`, `ssh`, `nc` only in the shipped registry | `registry/binaries/{git,ssh,nc}.yaml:10` |
| S6 | Credentials are presence-only and host-coarse; scopes and API registries are parsed but unused in queries | `openshell-prover/README.md:162-164`; `queries.rs:99` |
| S7 | Accepted risks: finding accepted only if **all** paths match; partial match retains unmatched paths | `accepted_risks.rs:126-156` |
| S8 | BC-prover coverage domains are exactly `[filesystem, network_l4, network_rest, process, landlock]`, pinned by CLI tests | `containment.rs:222-228`; `tests/cli.rs:80-86, 108-112` |
| S9 | `CheckResult` is **closed** to 4 states; `FilesystemAccess` closed to `{Read, Write}`; adding either is a breaking change | `containment.rs:350-355, 235-239`; `openshell-prover/README.md:62-65` |
| S10 | Filesystem containment = string identity or a boundary entry of `/`; a non-matching path against a **non-empty** boundary is `unresolved_filesystem_path`, never `Exceeds` (for the empty-boundary case see S11) | `containment.rs:1474-1478, 1460-1468` |
| S11 | Filesystem `Exceeds` is emitted **only** when the boundary's maxima list is empty | `containment.rs:1452-1458` |
| S12 | `..` segments are rejected at BC-prover parse time (unlike the enforcer, which keeps them literal) | `containment.rs:126-130` vs. `landlock.rs:801-809` |
| S13 | Unresolved workdir is a first-class `Unsupported` reason in both directions | `containment.rs:1261-1293` |
| S14 | The prover models an unresolved workdir as the literal `<OCI_WORKDIR>`; the enforcer omits it entirely | `containment.rs:35, 1430`; `policy.rs:171-193` vs. `landlock.rs:253-263` |
| S15 | The `landlock` domain decides only `hard_requirement`-monotonicity; *"does not attest successful Landlock installation"* | `containment/execution.rs:4-5, 81-96` |
| S16 | Process domain: only `sandbox`, `root`, `0`, and uids in `1..u32::MAX` are understood; root escalation from a non-root boundary is `Exceeds`; other changes are `Unsupported` | `containment/execution.rs:12-29, 52-80` |
| S17 | Decision cascade order is itself specified and tested (cancel → limits → timeout → shape → workdir → execution → equality → filesystem → network ×2 → deny-symlink) | `containment.rs:405-466`; tests at `2593, 3061`; `execution.rs:153-180` |
| S18 | Two network modes are always solved: `binary_identity_required ∈ {false, true}` | `containment.rs:433-455` |
| S19 | Binary matching disjoins over `binary` **and** `ancestor_binary` (process-ancestry authority) | `containment.rs:902-917`; `tests/runtime_parity.rs:513` |
| S20 | Action domain pre-canonicalises `path`: no `//`, `/./`, `/../`, `;`, `?`, `#`, no dot-segment tail | `containment.rs:833-844` |
| S21 | `action.host` is intentionally unconstrained (runtime globs raw proxy input pre-DNS) | `containment.rs:826-828` |
| S22 | Witnesses are re-validated against the concrete predicate; undecodable or non-canonical witnesses ⇒ `invalid_witness`, never silence | `containment.rs:578-592, 1094-1106, 1108-1146` |
| S23 | Structural fast path requires an **empty boundary deny set** and refuses `access` presets on both sides | `containment.rs:707-725, 746-773` |
| S24 | Concrete-witness search is capped at **8** candidate endpoints and never establishes containment | `containment.rs:596-598` |
| S25 | Eight aggregate resource limits precede model construction; `resource_limit` ⇒ `Inconclusive` | `containment.rs:36-43, 1934-2071` |
| S26 | Non-ASCII and NUL in network literals ⇒ `unsupported_policy_shape` in either input | `containment.rs:1924-1932` |
| S27 | Only L4-TCP and REST protocols are modelled; websocket/graphql/sql/json-rpc/mcp fail closed | `containment.rs:1699-1711, 1655-1697` |
| S28 | Network middlewares make the whole policy unsupported | `containment.rs:1524-1528` |
| S29 | Cedar schema filesystem surface is two context-free actions over one attribute-free hierarchy entity | `sandbox.cedarschema:19, 43-55` |
| S30 | The Cedar `Process` principal explicitly has **no working directory** | `sandbox.cedarschema:8-9` |
| S31 | Cedar-SymCC quantifies over **all** schema request environments, one compiled pair per environment | `cedar-analysis/src/lib.rs:258-282` |
| S32 | Cedar-SymCC runs cvc5 out-of-process, one per check, with `--tlimit`; enforcement never depends on analysis | `cedar-analysis/src/lib.rs:11-14, 235-245` |
| S33 | All Cedar-SymCC tests are skipped unless `CVC5` is set — cite their status with that caveat | `tests/implies.rs:33-36`; `tests/schema_coverage.rs:36-38` |
| S34 | The only differential oracle is Rego/`regorus` against the supervisor's L7 policy — userspace, not kernel | `tests/runtime_parity.rs:13-14, 26-91, 160-208` |
| S35 | Solver versions pinned: Z3 0.22.0 / z3-sys 0.14.0; cvc5 1.3.1 asserted at test time; cedar-policy 4.13.0 + symcc 0.7.0 from the `ai-openshell/cedar` fork | `Cargo.lock:10172-10193, 1088-1090, 1149-1151`; `tests/implies.rs:99` |

### 5.3 Encoding guidance

1. **Model the enforcer, not the policy.** The authored policy and the installed ruleset differ
   whenever a path is skipped (L16–L21), a workdir is absent (L15, S14), a symlink is refused (L23),
   or Landlock is unavailable (L34). Our soundness statement must quantify over
   `(image, uid, kernel ABI, compatibility mode)`, not over the policy document alone.

2. **Make `PathOpenMode` and `LandlockCompatibility` explicit model parameters.** The 3×3 table in
   §4(d) is the lowering function's branch structure; collapsing it loses the only behaviour that
   differs between a hard-requirement production launch and a best-effort one.

3. **Encode resolution as a kernel-mediated walk with a sticky mutability flag, not as string
   rewriting.** L24/L29/L30 cannot be expressed in a lexical path algebra. The natural encoding is a
   transition relation over `(dir_fd, pending_components, mutable_ancestor, symlink_count)` with the
   fixed bound of 40.

4. **Treat `REFER` as an *obligation*, not a fact.** D1–D5 must be discharged by probing the actual
   kernel before any rename/link monotonicity claim enters the paper. Per our zero-false-positive
   oracle rule, a `REFER`-based divergence prediction is not a finding until `sandbox-exec`/`bwrap`/
   Landlock execution confirms it.

5. **Keep `handled_access_fs` fixed at the v3 set but parameterise the kernel's supported set.**
   L2, L44, and D4 jointly describe two distinct divergence surfaces. *Below* v3, the
   optional-policy path requests more rights than the kernel supports and the crate's
   `CompatLevel` downgrade silently decides which survive — reachable whenever `prepare` or
   `prepare_current_user` runs without the baseline. *Above* v3, every right the kernel gained in
   ABI v4–v6 is left unhandled, so those operations are unrestricted by Landlock and confined (if at
   all) only by seccomp and the proxy. Both directions must appear as parameters of the model, not
   as constants.

6. **Reuse OpenShell's declared scope as our scope oracle, not as our baseline.** Their
   `coverage.domains` list and nine reason codes are a machine-readable statement of what a
   production sandbox vendor believes is decidable today. Where our checker decides something they
   return `Unsupported`, that contrast is a result; where we both decide, their answer is a free
   differential oracle for the network fragment.

---

## Verification Note

Every file path, symbol name, and line number in this document was read directly from
`targets/openshell` at the pinned commit recorded in `targets-manifest.json` and re-checked by
line-addressed extraction after drafting. Claims about the behaviour of the external `landlock` crate
(rows D1–D4) and about kernel `REFER` semantics (row D5) are explicitly marked unverified because
that source was not present in this checkout; they are obligations for the semantics team, not
findings. No code in `targets/openshell` was executed, and no kernel sandbox interface was invoked in
producing this analysis.
