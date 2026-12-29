# Wave 4 cross-family audit of the bounded verifiers

**Go for bounded regression checks on the shared fragment.** D1–D4 have passed
re-verification. **No-go for unconditional equivalence or soundness claims.**
A3 now agrees on additive Landlock grants in one layer. Tree evolution and
ancestor stability still limit comparisons. Record the world, interval and observation assumptions
and retain independent reachability checks.

The original audit recorded base `814c29b7220ad20a257c3c0b77d71c47f6a8498c`.
Its isolated checkout had a synthetic base commit `e8006ec` and tree
`8568dcc224434a1b3dd9fa5171c8350825e1f7a9`. Line references, archive hashes and
the original measurements in sections A–E refer to that snapshot. The addendum
records the post-fix run.

The upstream branch was not queried. All examples use synthetic data. No kernel
sandbox, production policy or external target was exercised. No finding establishes
a kernel behavior, a deployed vulnerability or a cross-platform kernel divergence.

## Readiness and consolidated findings

`VERIFIED-SOUND` means that the specified finite obligation passed with its
controls. `MODEL-BOUNDARY` marks an assumption or an observation that needs a
separate justification. `FIXED-AND-VERIFIED` marks a reproduced implementation
error whose regression checks now pass.
Severity concerns the effect on research conclusions. Paths below are relative
to `src/sandbox_verify/` unless stated otherwise. Test numbers refer to lines in
`tests/test_adversarial_audit.py`.

| ID | Classification | Severity | Reproduction and observed result | Recommendation |
|---|---|---|---|---|
| D1 | FIXED-AND-VERIFIED | High | `check_p2_equivalence` previously lost UNKNOWN in the first direction. Both UNKNOWN/UNSAT orders now return UNKNOWN with direction and reason. | Inspect `directional_results` for each verdict, witness and timing. Only two UNSAT results establish bidirectional agreement. |
| D2 | FIXED-AND-VERIFIED | High | `BoundedModelChecker.search` previously returned UNSAT for an empty interval. Negative or inverted bounds now raise `ValueError`. | Request `min_k=0` to check the initial state with an empty step list and a timing at depth zero. |
| D3 | FIXED-AND-VERIFIED | Medium | `derive_world` previously omitted `/w/docs`. Both implicit and explicit worlds now admit the read of `/w/docs/item`. | Declare absent targets consistently. An absent required ancestor raises `ValueError` identifying both paths. |
| D4 | FIXED-AND-VERIFIED | Medium | `BoundedModelChecker._extract` previously labeled a write with the link slot. The write now identifies the inode that gained the dirty bit. | Use the step path for the lookup name and the write inode for the modified resource. |
| A1 | VERIFIED-SOUND | Informational | Tests 101–187 and 336. Matched one-step P1, P2 and P3 controls across three backend families. | Retain explicit observations, comparable prepared views and benign controls. |
| A2 | VERIFIED-SOUND | Informational | Tests 252–324. All ten opcodes have feasible assignments. Pinned frame, topology and volume checks pass. | Keep the positive peer beside each negative judgment. |
| A3 | MODEL-BOUNDARY | High | Addendum #2 reconciles nested grants. Tree evolution and ancestor stability still differ. | Restrict comparisons to the shared domain and keep UNKNOWN separate. |
| B1 | VERIFIED-SOUND | Informational | Tests 426–509. Selected syntax, parameter handling, mask widths and setup outcomes match their contracts. | Preserve structured round trips and explicit rejection tests. |
| C1 | VERIFIED-SOUND | Informational | Tests 543–606. Three nontrivial transformations reach fixed points and satisfy bounded inclusion. | Require a read and write control in addition to inclusion. |
| C2 | VERIFIED-SOUND | Informational | Tests 642–671. L3 contraction preserves the tested residuals and component predicates. | Limit the conclusion to the selector vector. |
| D5 | VERIFIED-SOUND | Informational | Tests 687–765. Fixture checks, rendered table cells, archive membership, byte integrity and repeatability pass. | Recompute digests and scan each release candidate. |
| D6 | MODEL-BOUNDARY | Medium | Test 765 and `artifact/exporter.py:131-177`. The scanner checks specified text patterns. | Review attribution and disclosure context separately before any distribution. |

The four regression tests now require the repaired behavior. D1 injects
directional results to isolate the reducer. It does not measure solver timeouts.
D2 checks input rejection and uses real Z3 solves for valid intervals.

## A. Z3 encoding and anti-vacuity

### What the two solvers decide

The observation contract is in `docs/formal-semantics.md:123-163,165-217`.
The whole-tree checker unrolls successful operations over a mutable finite tree.
The local checker selects one entry, tracks its kind and permits a final transfer.
A reachable state with a different directory topology is outside the local
word model. The following distinctions matter when interpreting a result.

| Property | Whole-tree implementation | Local implementation | Comparison performed |
|---|---|---|---|
| P1 | `verifier/bmc.py:479-516`, `verifier/properties.py:108-124`. Access and unlink consult birth IDs. Creation consults the requested name. | `smt_verify/model.py:390-399`. Counts operations on exact observations, including transfers and descriptor commands. | One existing file with an explicit write exclusion, a successful read on that file and a writable sibling. Both SAT and UNSAT occur. |
| P2 | `verifier/properties.py:132-170,183-233`. Search each host direction and compare selected access classes on the host state. The workspace filter uses the first argument. | `smt_verify/model.py:410-425`. Compare feasible permitted requests after a common prefix. A transfer can be observed at either endpoint. | At depth one, compare a read profile with one editable file against the corresponding SBPL, bwrap and Landlock profiles. Keeping that edit gives UNSAT. Removing it gives SAT. |
| P3 | `verifier/bmc.py:518-532`, `verifier/properties.py:241-260`. Inspect the dirty bit behind a present name at the final step. | `smt_verify/model.py:400-409`. Track changed present values and transfer destinations in the backing view. | Use the same ordinary file at its initial name. P3 agrees with P1 in this fixture. No general implication between P1 and P3 follows. |

A successful write opening represents a potential data change in both examples.
The tests do not equate that abstraction with equality of host bytes after teardown.
The local query returns UNKNOWN without observations or when it cannot establish
its required ancestor frame (`smt_verify/model.py:339-349,370-375,429-435`).
Test 361 changes only the depth from one to two and obtains UNSAT then UNKNOWN,
while the benign read and write remain feasible. Whole-tree queries use explicit,
nonempty observations and worlds throughout the comparison.

### Transition review

| Source | Obligation and control | Classification |
|---|---|---|
| `verifier/filesystem.py:115-172,213-268,368-399` and `verifier/bmc.py:227-254` | The universe indexes names and volume prefixes. Initial nodes and free slots are separate. Enumerating `OP_NAMES` with pinned operands reaches each code in `verifier/semantics.py:47-73`, including both link kinds and a descriptor operation. | VERIFIED-SOUND |
| `verifier/filesystem.py:283-309,312-366` and `verifier/bmc.py:283-351,460-476` | For each opcode, first require SAT. Then disjoin changes to any unrelated existence, parent, name, dirty, birth or link field, plus depth for live nodes. That disjunction is UNSAT. Depth follows the parent equation on live nodes. Absent depth is only range constrained. | VERIFIED-SOUND |
| `verifier/bmc.py:354-433` and `verifier/filesystem.py:486-529` | Allocate a file, remove it and reuse its slot. Check the new birth ID and parent. Move a symbolic link and read it. Its target stays fixed. Directory hardlink and nonempty removal fail while regular-file link and empty removal succeed. | VERIFIED-SOUND |
| `verifier/bmc.py:435-457` and `verifier/filesystem.py:323-359,402-446` | Rename to a deeper parent, read the child, restore the directory and read again. Check both addresses, depths 3 and 4, parent edges and immutable child birth ID at all five states. Strict depth increase along live edges rules out a cycle. | VERIFIED-SOUND |
| `verifier/semantics.py:264-268,297-316,449-452` | The SBPL volume fixture rules out a different volume. Separate writable bwrap mounts rule out a cross-mount rename even on one volume. Same-volume and same-mount controls succeed. An independent create confirms a writable destination. | VERIFIED-SOUND |
| `verifier/bmc.py:382-416,438-443`, `verifier/filesystem.py:486-515` and `smt_verify/model.py:1-14,265-288` | Whole-tree lookup follows one final symlink and one hardlink indirection. Link creation includes a source-write condition. Rename needs a vacant destination. The local model treats newly created links as opaque and ends a word at transfer. Tests 281, 313 and 407 exercise the supported cases. | MODEL-BOUNDARY |

The canonical birth field and the current lookup address serve different purposes.
The child retaining its birth ID after a move is expected. A stale lookup would
leave the old address occupied or fail to resolve the new address. Test 295
checks both possibilities by refuting the negation of the full state predicate.

### Backend comparisons

* **SBPL, VERIFIED-SOUND on the shared fragment.** `ir/sbpl.py:80-111,384-425`,
  `verifier/semantics.py:218-244` and `smt_verify/sbpl_z3.py:20-23,87-111`
  use operation ancestry for applicability and the last applicable decision
  for precedence. Reversing a broad write denial and a data-specific grant
  reverses the result. With the same occupied entry, the mixed-case spelling
  succeeds under stored-case lookup, fails with textual matching alone and
  succeeds at the exact spelling in both models (tests 101 and 109).
  The APFS interpretation is conditional on the supplied spellings. The IR
  uses lowercasing of known names and the local tree case-folds components
  (`smt_verify/model.py:157-167,194-207`). The ASCII check establishes no
  Unicode or filesystem-wide equivalence.
* **bwrap, VERIFIED-SOUND on prepared views.** `ir/bwrap.py:177-252`,
  `verifier/semantics.py:287-316` and `smt_verify/bwrap_z3.py:37-70,83-131`
  replay the tested parent and child orders and honor the final remount.
  In test 137 the local model constructs the masked view from host nodes.
  The whole-tree input explicitly removes the hidden child. Both admit the
  sibling read and write, reject the masked read and return UNSAT for P1.
  Feeding both checkers an unadjusted host tree would change the premise.
* **Landlock, VERIFIED-SOUND on aligned masks.** `ir/landlock.py:153-176`,
  `verifier/semantics.py:342-357,410-433,454-476` and
  `smt_verify/landlock_z3.py:38-60,70-90` agree for independent file grants
  across ABIs 1–5 after applying the same supported masks. A missing object
  gets no attached rule when the IR explicitly records absence. Test 187
  sets the IR's unhandled REFER mode to `exdev`. At ABI 1 the cross-parent
  judgment fails. At ABIs 2 and 5 it succeeds for equal parent rights and
  fails for a destination-only additional right. The same-parent move and
  local structural feasibility are separately satisfiable.
* **Landlock, original nested-grant discrepancy (resolved in addendum #2).** With READ_FILE on `/w` and
  READ_DIR on `/w/docs`, test 173 admits a sibling file read in both models.
  For the nested file, `verifier/semantics.py:359-383` stops at the nearest
  nonzero rule and returns UNSAT. `smt_verify/landlock_z3.py:60-74,80-85`
  combines inherited and attached bits and returns SAT. The hardener also
  assumes additive coverage (`harden/landlock_hardener.py:160-167`). A shared
  interpretation and independent validation are required before pooling the
  results. The single-level examples do not settle that choice.

## B. Parsers and extractor

| Classification | Source | Executable check |
|---|---|---|
| VERIFIED-SOUND | `extractors/sbpl_parser.py:145-183,196-227,333-407,426-440,472-512` | Tests 426–460 verify 12 nested groups of all, any and not, an in-expression comment with an unmatched parenthesis, two operations, a bound parameter and a modifier. Quoted backslashes, a quote, tabs, newlines and regex escapes survive rendering. Four incomplete or unmatched forms raise the parser's error. |
| MODEL-BOUNDARY | `harden/sbpl_hardener.py:172-181` and `smt_verify/sbpl_z3.py:54-60` | An unbound parameter is representable in the AST. Test 465 requires a rejected plan and an UNKNOWN judgment. Resolve bindings before requesting a proof. |
| VERIFIED-SOUND | `extractors/bwrap_parser.py:122-195,272-278` and `harden/bwrap_hardener.py:82-101` | Tests 472 and 486 check ordered repeated destinations, one-shot permissions and size, tmpfs then remount, and preservation of tokens after the first separator. Four missing or malformed argument cases raise a parse error. |
| VERIFIED-SOUND | `extractors/ast_types.py:445-470,505-514` and `extractors/landlock_extractor.py:46-59,284-352` | Tests 495 and 509 compile temporary directories and files. A missing second path is skipped in best-effort mode and fatal in strict privileged mode. Both plans reject unresolved mandatory protection. |

The ABI expectations in test 495 are numeric constants independent of the mask
builders. For versions 1 through 5, directory masks are `1fff, 3fff, 7fff,
7fff, ffff` in hexadecimal. File masks are `0007, 0007, 4007, 4007, c007`.
The pure target-kind helper gives the same trimmed values for a device. No
device was opened.

## C. Hardening and completeness

**VERIFIED-SOUND for the three bounded inclusion checks.** Tests 543, 556 and
582 start with conflicting SBPL rules and overlapping globs, repeated bwrap
destinations and an ABI 3 Landlock layer carrying an extra high bit, respectively.
The check at test-file lines 522–540 compares the public pass output with a fresh
parse or dictionary decode, calls the pass again and compares serialized results.
Both input and output admit the declared read and write. At `k=4` the predicate
“after admits a request that before excludes” is UNSAT. Exchanging before and
after yields SAT for all three examples. That extra control distinguishes a
tightening from an identity transformation.

| Source | Classification | Interpretation |
|---|---|---|
| `harden/sbpl_hardener.py:71-98,108-139,179-193` | VERIFIED-SOUND | The two selectors share ancestors. Serializing and repeating the pass preserves the normalized rule sequence. |
| `harden/bwrap_hardener.py:273-331,358-373` | VERIFIED-SOUND | Both mounts at the repeated masked destination are read-only after normalization. The sibling edit remains usable. |
| `harden/landlock_hardener.py:129-178,204-222` and `smt_verify/landlock_z3.py:29-39` | VERIFIED-SOUND | The normalized handled mask is `0x7fff`. The two file masks become `0x0005` and `0x4007`. Target ABIs 0 and 6 raise. The local verifier returns UNKNOWN for these ABIs and negative handled or rule masks (test 606). |
| `smt_verify/hardening_proofs.py:41-50,63-69` and `smt_verify/model.py:320-336` | MODEL-BOUNDARY | Test 568 round-trips an empty mount list. P1, P3 and inclusion are UNSAT, as is the benign query. The certificate correctly fails. An ordinary mounted control admits both operations. Never infer usability from inclusion alone. |

**VERIFIED-SOUND for the L3 selector example.** Tests 642–671 exercise
`completeness/residuals.py:119-165,206-231,274-338`. Five simultaneous selectors
include nested and overlapping alternatives, adjacent globstars, a literal and
a subtree. For each of six prefixes, the contracted word is a subsequence, is
idempotent, has depth below the state count and reaches the identical residual.
A separate component predicate checks both words over all 91 continuations of
length zero through two on nine names, giving 546 prefix and suffix combinations.
The long prefix includes 64 repeated components. The tests also check every
representative and one extension by each alphabet representative, and reject
three malformed patterns.

**MODEL-BOUNDARY.** Equal residual states in the deterministic machine preserve
all future selector outputs by induction on the suffix. The independent finite
checks sample the translation from syntax to that machine. They do not establish
a filesystem quotient or a complete operation bound. The distinction appears in
`docs/formal-semantics.md:253-275`. Loop erasure need not produce a shortest word.

## D. Fixture, tables and anonymous export

**VERIFIED-SOUND on fixture inputs and rendered text.** Tests 687 and 694
exercise `oracle/materializer.py:50-95,174-208`. Eight invalid root, entry,
check, link and destination cases fail before a fixture is yielded. An internal
relative link resolves correctly and the fixture is removed. Test 706 checks
`eval/tables.py:144-153,166-182` against a literal expected row, including a
backslash, TeX metacharacters, angle brackets, a bar, an en dash and CRLF.
The check covers generated text through the table renderer. It does not invoke
a TeX engine.

**VERIFIED-SOUND for the measured inventories.** Test 765 uses
`artifact/exporter.py:20-44,85-128,184-204,215-230,232-301`. The base run uses
the explicit review inventory excluding only this new test from the working
selection. Its member names were also compared with the tracked allowlisted
files in the snapshot. The working run uses the unchanged default allowlist.
It includes the new test and excludes this report. Both runs leave source
rewriting disabled. The exporter parameterizes the target manifest.

| Inventory | Regular files | Scan findings | SHA-256 of each of two independently written archives |
|---|---:|---:|---|
| Base | 68 | 0 | `98d9b8f28898cf926eba6ed8abdde4beb5d597077e2c23cc8d2c3414031e42f9` |
| Working | 69 | 0 | `8785e4c5278b13ae0711703b9fb3213cd50e2ee561960921c490f2bae5a465e0` |

The test compares the sidecar, exported directory and sorted tar members, checks
each byte length and digest, and verifies neutral ownership, time and file modes.
It rejects Git components, private state and instruction files, notes, runs,
targets, unexpected paths and nonregular members. A second scan covers the
sidecar as well. An independent path check found zero local home or temporary
directory prefixes. The target manifest contains no absolute path keys or values.
Synthetic absolute paths remain necessary in the model fixtures.

**MODEL-BOUNDARY.** These checks cover explicit path and content patterns.
They cannot infer identity from prose, references or combinations of public
facts. Byte repeatability is measured within the recorded environment. Neither
result constitutes release approval.

## E. Reproduction and decision

Run from the checkout root in the prepared environment. The measured versions
were Python 3.13.14, pytest 9.2.0 and z3-solver 5.5.0.0.

```sh
PYTHONPATH=src python -m pytest -v tests/test_adversarial_audit.py
PYTHONPATH=src python -m pytest -q
```

The original starting suite passed 384 tests. The audit added 41 test functions
and 100 collected cases. That combined suite passed 484 tests, with no skips
or expected failures. For a single defect, append `-k p2_unknown_aggregation_record`,
`-k empty_search_interval_record`, `-k implicit_parent_construction_record` or
`-k link_write_witness_identity_record` to the first command.

The original audit required repairs to D1–D4 and a documented choice of
Landlock inheritance semantics before broadening the scope of the results.

## Post-Fix Re-Verification Addendum (D1–D4 Resolved)

**D1–D4 are FIXED-AND-VERIFIED within the bounded model.** The repair snapshot
initially collected 523 cases. The final run passed **170/170** in
`tests/test_verifier.py` and `tests/test_adversarial_audit.py` together
(59 verifier and 111 audit cases) and **534/534** repository-wide. Both runs
had zero failures, skips and expected failures.

* D1 covers all nine verdict pairs and three one-way outcomes. A SAT witness
  takes precedence over UNKNOWN. Otherwise any UNKNOWN blocks agreement.
  The first full run exposed a tie between data and namespace witnesses.
  P2 now prefers a direct data access at the same depth and retains the
  original SAT witness if the preference fails. An unlink-only control passes.
* D2 checks rejected intervals and timed SAT and UNSAT queries at depth zero.
* D3 checks transitive directory creation and explicit absence conflicts.
* D4 checks the write path, inode, effect and resource origin against a pinned
  link/write trace and its dirty-bit transition.

**Go for scoped regression use.** At the D1–D4 snapshot A3 remained a high-severity `MODEL-BOUNDARY`.
The whole-tree model used the nearest nonzero Landlock grant and the local
model combined inherited and attached rights. Keep results separate where
these assumptions or the ancestor and tree models differ. The offline checks
establish no kernel-level equivalence.

## Wave-4 Remediation Addendum #2 (AUD-01/02/03/08/09/10/15 Closed)

**A3 inheritance reconciled for the tested single layer.** Both Z3 engines
return SAT for a file write under a parent WRITE_FILE grant, including with
a READ_FILE grant on that file. The mutable checker combines grants over
the current ancestors and inode. It uses the requested or moved kind and
checks REFER on links and renames. ABI 1 and unhandled REFER exclude
cross-directory transfers. The reference is the [Linux 6.8 Landlock
documentation](https://docs.kernel.org/6.8/userspace-api/landlock.html#layers-of-file-path-access-rights).

The repaired Landlock fixture grants writes to the editable file and scratch
tree. Both engines return UNSAT for the same protected P1 and P3 observation
at depth one. The whole-tree checks remain UNSAT through depth four for
all three profiles, with read, edit and creation controls SAT. P2 distinguishes
Landlock from both other profiles on workspace removal at depth one.

* AUD-02 rejects inconsistent worlds and empty or unmapped P3 targets,
  checks initial satisfiability separately and labels empty P1 coverage.
* AUD-03 observes both rename endpoints, including replacement. P3 compares
  present final inode identity and possible modification with the initial
  binding. The brace fixture now reaches P3 in two moves.
* AUD-09 checks whole-component recursion, quoting and newline boundaries
  against residual membership. Read grants override read denials separately
  from the ambient baseline.
* AUD-10 rechecks the selected observation and decoded operands, inode and
  command against the model. Corrupted records fail replay.
* AUD-15 preserves individual SBPL bindings. Unknown mount options retain
  their token positions and possible operands for review. Dangling modifiers
  fail parsing. Archive checks enumerate the current allowlist.

**Offline verification** passed 255/255 focused cases and 602/602 repository
cases, with zero failures, skips or expected failures. Closure covers these
bounded checks. The standalone Landlock IR helper still uses nearest-rule
lookup. Tree evolution, ancestor stability, host bytes after teardown and
kernel behavior remain outside the agreement claim.

## Live-Kernel Feedback & Post-F14-FIX Closure Addendum #3

### Dual-kernel oracle feedback

Live execution of the 29-case conformance bundle against Linux 6.8
(`bubblewrap 0.8.0` and kernel Landlock LSM) and macOS `/usr/bin/sandbox-exec`
completed with the following observed results:

* **Linux 6.8 (`linux-live-v2.json`): 17/17 executed with zero startup blocks.**
  All seven paired before-vs-after cases diverged as predicted (`SRT-5`,
  `GEM-3`, `GEM-4`, `GEM-5`, `GEM-6`, `OSH-2` fail-open to `EACCES`, and
  `OSH-3` missing target), and the standalone `CDX-2` and `OSH-5` `REFER`
  probes reproduced their expected step outcomes.
* **macOS Seatbelt (`macos-live-v2.json`): 11/12 executed with zero startup
  blocks**, exposing three concrete defects that offline round-trip tests had
  not caught:
  1. **Upstream zero-day `GEM-10` in `google-gemini/gemini-cli`**:
     `seatbeltArgsBuilder.ts:219,223,281-293` emits double-escaped `\\.`
     inside raw SBPL `#"..."` regex literals (`(regex #"^.../(.*/)?\\.env$")`).
     On macOS `libsandbox`, `#"..."` unescapes only `\"` and passes `\\.`
     verbatim to the regex engine as a literal backslash plus any character, so
     direct `k=1` reads of `.env` succeeded live.
  2. **Matching raw-regex bug in `sbpl_parser.py` and `sbpl_hardener.py`**:
     `tokenize_sbpl` previously unescaped `\\` to `\` inside `#"..."` while
     `sbpl_hardener._regex` doubled `\` to `\\` when rendering `#"..."`. Those
     two opposite errors cancelled in offline round-trip tests while emitting
     broken `\\.env` regexes in hardened profiles (`macos_gem_ancestor_after`
     and `macos_gem_precedence_after`). Both have been fixed:
     `read_quoted(is_regex=True)` now preserves `\\` verbatim, `_regex` escapes
     only `\"`, and `harden_sbpl` adds `H-SBPL-6` (monotonic single-backslash
     repair of double-escaped raw regexes in positive `deny` positions) plus
     explicit `protected_read_paths` / `protected_read_patterns` guards.
  3. **macOS `xcrun` shim startup block (`macos_codex_platform_defaults_order`)**:
     `/usr/bin/python3` is Apple's `xcrun` shim and exited 1
     (`xcode-select: error`) under Codex's restricted read profile without
     `/Library/Developer/CommandLineTools`. `default_python_exe("sbpl")` now
     prefers the Apple-signed Command Line Tools `Python3.framework` binary
     (falling back to `/usr/bin/python3`), and
     `macos_codex_platform_defaults_order` adds scoped CLT runtime read,
     ancestor-metadata, and `file-map-executable` rules outside the synthetic
     workspace and canary paths without altering CDX-5 behavior.

### Unified post-F14-FIX verification & anonymous export

* **Pipeline reconciliation**: Updated `src/sandbox_verify/pipeline.py` for
  post-F14-FIX `PolicySpec` `read_baseline` separation and whole-component `**`
  validation (`AUD-09`), reconciled `SRT-1` and `CDX-2` under `AUD-03`
  rename-replacement semantics (sealing enclosing `bwrap` subtrees against
  4-step parent directory swaps), separated `GEM-1` (`sub/canary.cfg` subpath
  `k=2` rename bypass) from `GEM-10` (`.env` `k=1` raw-regex bypass), and added
  `GEM-10` to the E2E suite. All **18/18** real-compiler E2E cases pass
  (**16/16** defects Z3-synthesized, **2/2** negative controls UNSAT, **18/18**
  hardened UNSAT with benign non-vacuity SAT and `smt_verify` `CERTIFIED`).
* **Full repository test suite**: `PYTHONPATH=src python -m pytest -q` passed
  **639/639** cases with zero failures, zero skips, and zero expected failures
  (Python 3.13.14, pytest 9.2.0, z3-solver 5.5.0).
* **Strict anonymous export**: `python -m sandbox_verify.artifact.cli export --strict`
  passed across **76** exported regular files (`19` excluded) with **0**
  double-blind hygiene findings (`passed: true`), and `HygieneScanner` confirmed
  0 findings on `docs/wave4-adversarial-audit.md` and `e2e-discovery-report.json`.
