# Wave 4 soundness audit of the filesystem policy verifier

## 1. Executive verdict and ISSTA 2027 readiness

**No-go for a unified compiler soundness, completeness or kernel-validation claim.** The finite graph lemmas and a carefully scoped evaluation of synthetic models are defensible. The strongest blocker is a direct disagreement on the project's own hardened Landlock example. At one step the mutable checker reports `unsat` for P1 and P3. The local checker reports `SAT` for both on the same grants and the same protected file. The difference already exists at setup. Neither result establishes OS behavior.

**Revision boundary.** The assigned worktree exposed only `master` at `9ef0839069920571807beb7b73f3c89787b38c26`, tree `8568dcc224434a1b3dd9fa5171c8350825e1f7a9`. Local `git rev-parse --verify '814c29b^{commit}'` returned `fatal: Needed a single revision`. The relationship to `rl/trunk@814c29b` is unverified. All line numbers below refer to this snapshot, before any recommended changes. To compare without relying on Git history, the 68 default-selected source files in `src/sandbox_verify/artifact/exporter.py:20-30` have aggregate SHA-256 `7740892b5952667e8669f9bfec26ecd6030b44231e68924a48b7a53cca5c4029`. Hash the concatenation, in relative filename order, of each UTF-8 filename, a NUL byte and the raw SHA-256 digest of the original bytes, before sanitization.

**Execution.** With the supplied project environment, `PYTHONPATH=src`, bytecode writes disabled and pytest's cache provider disabled, `python -m pytest -v` collected 384 tests and exited 0 on Darwin, Python 3.13.14, pytest 9.2.0, pluggy 1.7.0 and Z3 5.5.0. The exact final line was `384 passed in 14.66s`. There were **0 failures, 0 errors, 0 skips, 0 xfails and 0 reported warnings**. The suite used its configured target fixtures, static compiler tests and local unconfined POSIX checks. Independent probes used synthetic inputs. No backend was run and this audit produced **zero kernel confirmations**. See `pyproject.toml:23-25`, `targets-manifest.json:3-6`, `tests/test_extractors.py:1-5` and `tests/test_oracle.py:23-38`.

| Pillar | Freeze gate | Passing tests by module | Ready evidence and blocking limit |
|---|---|---|---|
| 1. Z3 engines | FAIL | `test_verifier` 59, `test_smt_verify` 34 | Symbolic choices are real. Inconsistent worlds, different effects and incompatible rights rules prevent a common verdict. |
| 2. Small scope | PASS for the conditional theorem | `test_completeness_lemmas` 91 | The finite graph checks have independent controls. Instantiating T1 for either engine remains open. |
| 3. Hardening | FAIL | `test_harden` 41 | Some paired certificates succeed. Four study rows lose every sampled benign operation. |
| 4. Extraction | FAIL | `test_extractors` 17 | Order and several structured forms survive. Multiple parameters, unsupported input and the AST-to-IR boundary need checks. |
| 5. Oracle, evaluation and export | FAIL | `test_oracle` 66, `test_eval` 50, `test_artifact` 26 | Previews are offline and archive controls work. Evidence types and identity screening do not enforce the publication gate. |
| 6. Regression and claim consistency | FAIL | All 384 above passed | The suite is green. Revision identity and conflicting descriptions of completed validation block a freeze. |

The score is one scoped pass and five failed gates. The register contains 5 critical and 14 major findings, 2 minor findings and 3 verified controls. Severity below refers to the inference or publication decision at risk. A discrepancy between mathematical models is never classified here as a production defect. The review covers internal consistency of the four supplied documents. It does not independently authenticate their external citations or any upstream runtime.

## 2. Severity-ranked findings register

### AUD-01 · CRITICAL · Pillars 1 and 3 · The hardened Landlock verdict changes with the engine

**Cause.** `src/sandbox_verify/ir/landlock.py:179-205` chooses the nearest rule. `src/sandbox_verify/verifier/semantics.py:342-383` ORs grants on one inode but stops walking at the first nonzero mask. `src/sandbox_verify/smt_verify/landlock_z3.py:41-68` and `src/sandbox_verify/harden/landlock_hardener.py:160-175` use additive grants across ancestors in one layer. The handwritten profile attaches a read-only child under a writable parent in `src/sandbox_verify/verifier/benchmarks.py:1106-1128`. The expected result in `tests/test_verifier.py:677-714` checks that handwritten profile with the first interpretation only.

**Observed.** A parent write bit alone gave `sat/sat` for a file write. With an additional read-only file rule it gave `unsat/sat`. Translating all four grants of the hardened fixture, including auxiliary roots and setup kinds, gave P1/P3 `unsat unsat` versus `SAT SAT` at k=1. The ordinary read, write and creation controls in the mutable engine were all `sat`. Section 3 gives the exact comparison.

**Patch · formal.** Specify the layer algebra explicitly. For the additive model, OR applicable masks over the current ancestors and object within each layer, intersect restrictions across layers and use the same computation for explanations. Replace the nearest-rule control with a separately named alternative semantics if retained. Require paired tests on the existing fixture before asserting parity. **Audit** should retire its “all three” claim at `src/sandbox_verify/verifier/benchmarks.py:1021-1023` until the results agree under a declared interpretation.

### AUD-02 · CRITICAL · Pillar 1 · Inconsistent worlds and empty searches yield ordinary UNSAT

**Cause.** `src/sandbox_verify/verifier/filesystem.py:216-239` allocates one initial node per declaration. The distinct-edge invariant at `src/sandbox_verify/verifier/filesystem.py:347-359` contradicts duplicate live bindings fixed at `src/sandbox_verify/verifier/filesystem.py:368-390`. `src/sandbox_verify/verifier/bmc.py:227-254` builds the conjunction without checking it separately. Its search at `src/sandbox_verify/verifier/bmc.py:544-591` also succeeds vacuously for an empty range. P3 drops absent observation IDs at `src/sandbox_verify/verifier/bmc.py:518-532`.

**Observed.** Duplicating one regular file changed `build(0), build(1), P1(1)` from `sat sat sat` to `unsat unsat unsat` under the same permissive policy. Bounds 0 and −1 each returned `unsat {}`, with no solve recorded. Empty P3 returned `unsat` versus `UNKNOWN`. A requested but undeclared P3 slot returned `unsat` versus `SAT` because the local model inserts it. An empty explicit exclusion set is mathematically vacuous and needs its own coverage label.

**Patch · formal.** Validate normalized uniqueness, parent kinds, present/absent disjointness, aliases, pool capacities, requested observations and bound order before search. Solve the initial invariants independently and surface inconsistent input or solver unknown. Evaluate legitimate zero-step endpoint queries explicitly. Return separate coverage for empty or partially mapped targets. Require a satisfiable base and per-operation positive controls for each reported safety row.

### AUD-03 · CRITICAL · Pillar 1 · P1 and P3 omit binding or host-value observations

**Cause.** `docs/formal-semantics.md:87-95` and `docs/formal-semantics.md:133-142` include changed bindings. `src/sandbox_verify/verifier/bmc.py:435-457` implements rename but `src/sandbox_verify/verifier/bmc.py:479-516` has no rename term and tests several other operations at the birth address. P3 tests an occupant's dirty bit, while `docs/formal-semantics.md:203-217` compares a present final value at the original location after teardown. The local model counts transfers and possible updates at `src/sandbox_verify/smt_verify/model.py:389-409`. Its P1 also counts descriptor commands as write exclusions by convention (`src/sandbox_verify/smt_verify/model.py:8-14`).

**Observed.** With a clean file, vacant observed destination and no fresh allocation slots, a one-step rename placing an occupant there was `sat`. Conjoining the BMC's own `policy_violation` made it `unsat`. BMC P1 and P3 both returned `unsat`. Local P1 and P3 returned `SAT` on the same name observations. The local model also admits independent creation, so the forced BMC conjunction isolates the omitted event. Presence where the initial value was absent already decides the host comparison.

**Patch · formal.** Build one event projection with both rename endpoints, the link destination, canonical access locations and explicit command context. Keep birth-object protection as a separate predicate. For P3 compare tagged host values with the initial snapshot, including private mount projection, equal replacements, missing observations and the zero-step stop. Until values are modeled, rename the dirty-bit and possible-update queries and qualify each direction of approximation.

### AUD-04 · CRITICAL · Pillar 1 · A directional UNKNOWN can become agreement

**Cause.** `src/sandbox_verify/verifier/properties.py:183-233` returns the last direction when neither search produced SAT. It also overwrites the reason with an agreement message unconditionally. `src/sandbox_verify/verifier/bmc.py:572-582` did preserve the original solver reason.

**Observed.** Injecting directional `BMCResult` values into `BoundedModelChecker.search` gave `unknown, unsat → unsat` and `unsat, unknown → unknown`. Both details said `unit and unit agree on all workspace steps with k<=1`. This deterministic aggregation test used a stub. No solver timed out.

**Patch · formal.** Return a witness on either SAT. Otherwise propagate every unknown direction and reason. Issue symmetric agreement only after two completed UNSAT searches, and label a requested one-way check as inclusion. Test both permutations, a one-way call and the SAT-after-unknown case.

### AUD-05 · CRITICAL · Pillars 5 and 6 · The evidence channel cannot certify kernel execution

**Cause.** `src/sandbox_verify/oracle/runner.py:50-87` rejects live backend execution and serializes a local run as `live` with backend `unconfined`. `src/sandbox_verify/oracle/schema.py:154-179` converts nested records without checking mode/backend consistency. `src/sandbox_verify/eval/parser_bench.py:58-63` accepts a free-text outcome, which `src/sandbox_verify/eval/tables.py:31-44` and `src/sandbox_verify/eval/tables.py:103-118` import and render. Normal evaluation generates only corpus, complexity and parser rows (`src/sandbox_verify/eval/cli.py:28-34`).

**Observed.** Direct live mode raised `live backend execution is unavailable`. Passing tests explicitly assert `("live", "unconfined")` and exit code 0 with step errors (`tests/test_oracle.py:164-171`, `tests/test_oracle.py:197-203`). Independent in-memory round trips accepted `live sbpl None 0` and `unrecognized sbpl None 0` for mode, backend, exit and outcome count. An injected, evidence-free table row rendered as `| Oracle | synthetic | sbpl | CONFIRMED | 0.000 |`. No automatic promotion of a dry run or actual miscount was observed.

**Patch · audit.** Serialize `dry_run` and `unconfined_check` distinctly. Reject all claimed confined results on this offline path. Require a typed, separately validated evidence record binding the case, program and witness digests, platform, installation status, step outcomes, expected property and final observations before allowing a confirmation in either importer or renderer. Report no eligible confirmations while such evidence is unavailable. Test missing outcomes, step errors, timeout, unknown mode and a mislabeled preview.

### AUD-06 · MAJOR · Pillars 1 and 2 · Three different P2 questions share one name

**Cause.** `docs/formal-semantics.md:183-199` compares unions of reachable judgments at a chosen cost. `src/sandbox_verify/completeness/quotient.py:70-94` compares first-appearance maps, which decides that equality for every horizon on supplied finite graphs. `src/sandbox_verify/verifier/properties.py:132-170` tests component permissions on an accepting backend's run, filters on the first operand and omits the peer's feasibility and full transfer check. `src/sandbox_verify/smt_verify/model.py:410-425` compares feasibility and permission by XOR after a common local prefix, including a workspace transfer destination. Both omit descriptor differences from the final comparison.

**Observed.** With a nonempty nested directory, one identity bind versus the same bind plus a second identity bind on that directory gave BMC `unsat` and local `SAT` at k=1. A fixed cross-mount rename had feasibility-plus-permission `sat, unsat` in both engines. The BMC explicitly excludes this distinction (`src/sandbox_verify/verifier/semantics.py:297-316`). Two finite graphs reaching judgment `j` in one step under different labels gave `same_reach=True`. `tests/test_completeness_lemmas.py:383-391` also passed for equality at 1 despite disagreement at 0.

**Patch · formal.** Separate decision comparison, common-prefix execution comparison and P2 reachable-set equality in APIs and results. For P2 define the cost, observer, workspace map and mixed-effect projection, then compare per-side first occurrence for every mapped judgment through k. Require two prepared systems and flag unmapped observations. Search both directions at each depth before advertising global shortestness.

### AUD-07 · MAJOR · Pillars 1 and 2 · State and request domains are materially different

**Cause.** `src/sandbox_verify/verifier/filesystem.py:77-104` bounds names and slots. Its resolver follows one final link (`src/sandbox_verify/verifier/filesystem.py:486-514`). `src/sandbox_verify/verifier/bmc.py:331-415` restricts reads to files, conditions creation on a free slot and requires a writable source for hard links. `src/sandbox_verify/smt_verify/model.py:146-192` inserts implicit parents. Its local word fixes the entry, uses setup parents and vacant transfer destinations, and ends after a transfer (`src/sandbox_verify/smt_verify/model.py:265-289`, `src/sandbox_verify/smt_verify/model.py:352-389`, `src/sandbox_verify/smt_verify/model.py:423-436`). The ancestor check at `src/sandbox_verify/smt_verify/model.py:339-349` is a setup query for P1/P3. An inductive frame proof remains open.

**Observed.** A one-link read was `sat` and a two-link read `unsat` although both link creations together were `sat`. A setup symlink gave local `UNKNOWN`. A missing parent needed two steps in the mutable world. Locally, explicit parent absence gave `UNSAT, UNKNOWN` at bounds 1 and 2, while omission gave `SAT, SAT`. Section 4 records the allocation and multi-root controls.

**Patch · formal.** Emit the complete support domain, implicit-parent convention, slot budget, link budget, mount view and transfer restrictions in each result. Reject or mark unresolved requests outside that domain. For any broader claim, model evolving parent and alias state, link resolution and failure cost, or discharge a projection and lifting proof for the restricted fragment.

### AUD-08 · MAJOR · Pillars 1 and 4 · Request type, REFER and ABI are not shared parameters

**Cause.** `src/sandbox_verify/verifier/filesystem.py:164-172` infers the kind of a vacant leaf from the absence of children. `src/sandbox_verify/verifier/semantics.py:218-226` and `src/sandbox_verify/verifier/semantics.py:401-422` use this static kind for a creation decision. `src/sandbox_verify/smt_verify/model.py:252-263` and `src/sandbox_verify/smt_verify/landlock_z3.py:19-21` use the requested kind. The BMC defaults unhandled REFER to unrestricted (`src/sandbox_verify/ir/landlock.py:153-175`, `src/sandbox_verify/verifier/semantics.py:454-476`). The local model masks by ABI, excludes ambient REFER and checks moves for both transfer types (`src/sandbox_verify/smt_verify/landlock_z3.py:29-59`, `src/sandbox_verify/smt_verify/landlock_z3.py:70-90`).

**Observed.** With MAKE_DIR as the only grant, a directory creation at a vacant leaf was `unsat/sat`. Cross-directory rename with ABI 1 was `sat/unsat`. Extractor and offline helper masks agreed at ABIs 1–5, respectively `8191, 16383, 32767, 32767, 65535`. `AccessFs.from_all(6)` returned `65535` while local P1 returned `UNKNOWN`. See `src/sandbox_verify/extractors/ast_types.py:444-470`, `src/sandbox_verify/oracle/landlock_helper.py:13-30` and `tests/test_smt_verify.py:330-371`.

**Patch · formal.** Pass the requested created kind or actual moved kind to the policy. Use a shared validated ABI/mask constructor and explicit unhandled-REFER interpretation, including link and rename. **Audit** should separate requested ABI, available ABI, compatibility and layer disposition in the extraction record. Retain unsupported versions as unresolved. No kernel rule is inferred from these probes.

### AUD-09 · MAJOR · Pillars 1 and 3 · Reference selectors and read exceptions drift during lowering

**Cause.** `docs/formal-semantics.md:30-57` defines quoted characters and whole-component recursion. `src/sandbox_verify/completeness/residuals.py:119-165` implements quoting, while `src/sandbox_verify/ir/policy.py:166-214` uses regex dot and a dollar anchor without the same quoting discipline. The reference read exception discharges a denial (`docs/formal-semantics.md:74-85`). `src/sandbox_verify/ir/policy.py:269-288` applies denial first. `src/sandbox_verify/harden/sbpl_hardener.py:108-121` moves specific denials after grants. `src/sandbox_verify/harden/diagnostics.py:164-188` infers a glob from a plain string, including exact names supplied by `src/sandbox_verify/smt_verify/hardening_proofs.py:84-90`.

**Observed.** On the quoted star and two newline controls in section 4, residual membership and IR matching disagreed. Overlapping read allow and deny gave `read_allowed=False`. In the actual `read-exception` study row (`src/sandbox_verify/eval/corpus.py:152-154`) the intended read went `True → False`. A literal name containing a star passed to stock certification gave benign `UNSAT`, versus `SAT` and `certified=True` with an explicit `ProtectedPath` literal.

**Patch · formal.** Share the validated selector AST and explicit baseline, exception and protection sets between policy evaluation and normalization. Preserve read exceptions as set difference or equivalent disjoint guards. Wrap all exact certificate names as literals. Test escaped punctuation, newlines, zero-component recursion and overlap with an independent reference evaluator.

### AUD-10 · MAJOR · Pillars 1 and 3 · SAT evidence can identify the wrong observation

**Cause.** `src/sandbox_verify/verifier/bmc.py:680-697` reconstructs a target from path-denial heuristics or the first protected entry. `src/sandbox_verify/verifier/properties.py:268-295` chooses a command domain but the goal fixes only operation and path. `src/sandbox_verify/smt_verify/model.py:301-317` emits supplied benign steps only. The general solver returns a status and potentially a target without model-derived steps.

**Observed.** Protecting `b,a` in that order while permitting a write only to `a` returned `sat`, step `/ws/a`, reported target `/ws/b`. Requesting command 110 with domain `(80,110)` produced `sat cmd=80` when only 80 was granted. Permissive P1 at k=1 had witness lengths `1,0` in the two engines. Local benign steps are independent setup checks (`src/sandbox_verify/smt_verify/model.py:320-336`).

**Patch · formal.** Bind an observation ID and hit index in the formula. Decode that index, both operands, slot, command and exact active prefix from the model. Constrain an explicitly requested command even with a caller-supplied domain. Replay the decoded observer in the same model and require agreement before rendering. Label independent controls separately from traces.

### AUD-11 · MAJOR · Pillars 2 and 6 · No small-scope instantiation for the implementations

**Cause.** T1 at `docs/formal-semantics.md:276-302` is conditional on a finite L2 quotient, adequate observers and consistent depth-bounded representation. `src/sandbox_verify/completeness/bounds.py:104-136` validates the initial depth and operation names of a caller-supplied graph with opaque arguments. `src/sandbox_verify/completeness/bounds.py:139-179` sets a family filter of `D_sel + 2` and minimizes per judgment over initial cases. `src/sandbox_verify/completeness/bounds.py:182-215` maximizes these minima across supplied models. Neither function constructs a quotient of either verifier.

**Observed.** The same selector family gave `D_sel=4` and nine residuals for two inspection models, yet the access/access/stop triples were `(3,3,4)` and `(5,5,6)`. A depth-four opaque operand on a rename edge was accepted at initial limit 2. `mkdir`, `link` and `fcntl_op` each raised `outside the fragment alphabet`. The tests explicitly construct a bit-record observer (`tests/test_completeness_lemmas.py:507-551`), with no underlying filesystem transition proof.

**Patch · formal.** Keep the conditional theorem. Report the family and class quantifiers with every horizon, name the filter as an input restriction and prevent automatic transfer to either solver. Any implementation cutoff needs a mapping of actual reachable states, observable outcomes, all labeled successors and depth-preserving names. Exclude each unsupported case explicitly.

### AUD-12 · MAJOR · Pillar 3 · A usable plan and a normalized plan can differ

**Cause.** For an existing protected name, `src/sandbox_verify/harden/landlock_hardener.py:160-178` strips write rights from all overlapping grants and issues a warning about siblings. Only errors trigger `rejected` (`src/sandbox_verify/harden/diagnostics.py:53-66`). Missing mandatory names take the rejection path at `src/sandbox_verify/harden/landlock_hardener.py:103-119`. The certificate at `src/sandbox_verify/smt_verify/hardening_proofs.py:63-69` checks both benign modes but has no required creation, rename or per-root workload contract.

**Observed.** With a shared writable parent the pass returned `rejected=False` and `H-LL-2 warning`. Benign operations fell from 2 to 1, false-block rate `0.5`, and the certificate failed. A separate write grant for the benign file restored `certified=True`. Missing mandatory targets were rejected for both path-based passes. `tests/test_harden.py:543-551` and `tests/test_smt_verify.py:294-327` passed.

**Patch · formal.** Accept a list of mandatory benign operations per root. Where an exact carve-out cannot be represented, reject loss of any mandatory operation. Return a separately typed degraded plan only under explicit compatibility settings. Require a consistent lookup snapshot, nonempty workload and the relevant creation and transfer controls for each claimed certificate.

### AUD-13 · MAJOR · Pillars 3 and 5 · The headline rate conflates existing exclusions with added controls

**Cause.** `src/sandbox_verify/artifact/hardening_study.py:111-134` samples one shortest match and adds a control. The path projection skips ReadDeny (`src/sandbox_verify/artifact/hardening_study.py:153-177`). The fixture populates files and measures sampled reads/writes (`src/sandbox_verify/artifact/hardening_study.py:237-278`). The JSON separates controls, but `src/sandbox_verify/artifact/hardening_study.py:282-327` projects Table 3 to ID, backend, changed records and latency. `tests/test_artifact.py:43-50` allows zero benign survivors per row. Lines `tests/test_artifact.py:68-77` require survivors only in aggregate.

**Observed.** The 75-row rerun had 34 protected writes per backend, including 25 added controls. Existing SBPL and mount exclusions were already blocked 9/9 before hardening. One SBPL and three Landlock rows retained zero sampled benign operations. Table 3's fields were `benchmark_id, backend, rules_changed, latency_ms`. Section 4 gives the actual denominators.

**Patch · audit.** Render existing exclusions, new controls, losses, eligible operations, zero-survivor rows and rejected plans separately in JSON and tables. Preserve numerator counts directly and flag undefined rates. Mark unsampled read denials and future-name operations as unmeasured. Keep repeated timing and structural checks as separate columns.

### AUD-14 · MAJOR · Pillars 3 and 4 · The usability evaluator can disagree with the proof interpreter

**Cause.** `src/sandbox_verify/harden/metrics.py:64-101` uses list order. `src/sandbox_verify/smt_verify/sbpl_z3.py:38-42` and `src/sandbox_verify/smt_verify/bwrap_z3.py:37-43` sort on stored order. For rename, `src/sandbox_verify/harden/metrics.py:119-132` checks two local rights plus REFER for Landlock. It omits the local solver's parent mask inclusion and mount identity checks (`src/sandbox_verify/smt_verify/landlock_z3.py:72-89`, `src/sandbox_verify/smt_verify/bwrap_z3.py:121-130`).

**Observed.** Reversing the stored SBPL rule list while preserving order IDs yielded `operation_allowed=True` and local benign `UNSAT` for the same write. For cross-parent rename with extra destination rights and for rename across distinct writable mounts, the metric returned `True` while each fixed Z3 request returned `unsat`. These are prospective workload limitations. The current study samples no renames.

**Patch · audit.** Normalize and validate order once. Supply setup metadata and call the same feasibility and permission predicates for paired metrics, or declare the unsupported operation unmeasured. Check the two rename controls and shuffled AST ordering against the formal line's interpreter.

### AUD-15 · MAJOR · Pillar 4 · Parameter lists and unknown syntax can narrow a query silently

**Cause.** `src/sandbox_verify/extractors/sbpl_parser.py:409-424` and `src/sandbox_verify/extractors/sbpl_parser.py:444-469` retain many values but only the last parameter name. `src/sandbox_verify/smt_verify/sbpl_z3.py:54-60` replaces the entire value vector with that binding. Unrecognized operation labels can simply be disjoint at `src/sandbox_verify/smt_verify/sbpl_z3.py:87-95`. The mount parser at `src/sandbox_verify/extractors/bwrap_parser.py:135-161` and `src/sandbox_verify/extractors/bwrap_parser.py:253-278` assumes zero arguments for unknown options and returns even with pending modifiers.

**Observed.** A two-parameter literal had `values=['/ws/a','/ws/b']` and `param_name='B'`. The first-file read was `True` in metrics and `UNSAT` in local non-vacuity. One parameter gave `SAT`, an unresolved parameter, unknown filter and unresolved condition each gave `UNKNOWN`. A synthetic unknown operation gave `UNSAT`. A synthetic value-taking unknown flag before a bind left zero mounts and four command tokens, with P1 `UNSAT`. A trailing size modifier also gave zero mounts and `UNSAT`. Known-order and single-parameter tests passed (`tests/test_extractors.py:155-197`, `tests/test_extractors.py:223-336`).

**Patch · formal.** Preserve an ordered list of scalar-or-parameter operands and resolve each independently. Check operation, filter, modifier and argv support before constructing a proof query. Keep raw syntax for diagnostics, reject unknown arities and dangling modifiers, and map unresolved preparation to UNKNOWN.

### AUD-16 · MAJOR · Pillar 4 · Structured extraction does not establish a unified lowering

**Cause.** `src/sandbox_verify/extractors/ast_types.py:610-624` and `src/sandbox_verify/extractors/ast_types.py:672-703` describe parsed profiles with provenance. `src/sandbox_verify/ir/unified.py:29-54` and `src/sandbox_verify/ir/unified.py:75-87` require different profiles and a name. The BMC constructs benchmark IR by hand (`src/sandbox_verify/verifier/benchmarks.py:1134-1155`). The local proof modules accept extractor ASTs. No checked translation between these representations was identified.

| Extractor | Evidence actually available | Remaining obligation |
|---|---|---|
| sandbox-runtime | Node invokes the two wrapper builders, then the extractor parses output (`src/sandbox_verify/extractors/sandbox_runtime.py:112-140`, `src/sandbox_verify/extractors/sandbox_runtime.py:201-211`, `src/sandbox_verify/extractors/sandbox_runtime.py:304-328`). | Bind built distribution bytes to source pins. Distinguish wrapper metadata from installation. |
| Gemini | Source checks and reconstructed profiles with stable destination sorting and skip metadata (`src/sandbox_verify/extractors/gemini_cli.py:192-207`, `src/sandbox_verify/extractors/gemini_cli.py:624-679`). | Establish compiler-output parity on the supported subset. Retain ordered setup and omitted paths. |
| Codex | Parameterized SBPL assembly and reconstructed mount words (`src/sandbox_verify/extractors/codex.py:612-623`, `src/sandbox_verify/extractors/codex.py:810-866`). | Preserve the retained-file ledger required by `docs/audit-catalog.md:46-50` and `docs/audit-catalog.md:97-99`. A source token or FD number alone cannot establish identity or lifetime. |
| OpenShell | Preparation and baseline are separate extractor entry points (`src/sandbox_verify/extractors/openshell.py:158-199`, `src/sandbox_verify/extractors/openshell.py:246-278`). | Keep the layers separate and preserve installation/degradation independently of modeled preparation success (`docs/audit-catalog.md:123-135`). |

**Observed.** Feeding a synthetic `TargetExtractionResult.to_dict()` into `UnifiedSandboxIR.from_dict` for each backend yielded `KeyError 'name'` three times. This tests direct interchange only. All 12 parser fixtures passed order and same-type JSON checks (`src/sandbox_verify/eval/parser_bench.py:155-177`). An argument FD, data FD and device operation each yielded local `UNKNOWN`. A stored seccomp FD plus an identity bind yielded `SAT` for the mount-only query. The parser retains FD strings (`src/sandbox_verify/extractors/ast_types.py:311-317`), while the local view only handles selected mount operations (`src/sandbox_verify/smt_verify/bwrap_z3.py:28-65`).

**Patch · formal.** Provide a partial typed adapter with one-to-many source IDs, ordered rules and mount actions, resolved parameters, rights layers, prepared object identities and explicit unsupported outcomes. **Audit** should compare decisions after translation and report coverage by backend and unsupported reason, separately from serialization equality. Keep the scope limited to mount decisions where other layers are uninterpreted.

### AUD-17 · MAJOR · Pillar 4 · The YAML subset and preparation status lose distinctions

**Cause.** `src/sandbox_verify/extractors/openshell.py:59-94` sets different workdir defaults between direct and parsed configuration. Lines `src/sandbox_verify/extractors/openshell.py:105-155` use line splitting, unconditional comment stripping and comma splitting. `src/sandbox_verify/extractors/landlock_extractor.py:242-278` and `src/sandbox_verify/extractors/landlock_extractor.py:352-376` use `enforced` for a simulated preparation outcome. This cannot establish installation under `docs/audit-catalog.md:218-222`.

**Observed.** Quoted scalar `/ws/A#1` became `['/ws/A']`. A quoted inline item `/ws/a,b` became `['/ws/a', 'b']`. Default `include_workdir` was `True` directly and `False` after parsing an empty filesystem section. Using a synthetic resolver with one directory present and one name missing, the current-user modes and privileged best-effort returned `(enforced=True, fatal=False, rules=1)`. Privileged hard requirement returned `(False, True, 0)`. This matches the implemented branching at `src/sandbox_verify/extractors/landlock_extractor.py:284-335`. No installation was measured.

**Patch · formal.** Use a schema-checked parser or reject unsupported quoting and collection forms. Unify omitted-field behavior against a declared input contract. Store preparation, requested compatibility, opener mode and installation disposition independently. Require explicit layer composition before checking combined authority.

### AUD-18 · MAJOR · Pillars 5 and 6 · A clean scan is insufficient for anonymous release

**Cause.** `src/sandbox_verify/artifact/exporter.py:20-44` allows two recursive trees and recognizes selected host path families. The default identifier list is empty (`src/sandbox_verify/artifact/exporter.py:131-159`). `src/sandbox_verify/artifact/cli.py:35-60` makes a failing exit status optional. No required-file reconciliation occurs at `src/sandbox_verify/artifact/exporter.py:256-301`.

**Observed.** The read-only inventory and in-memory scan in section 5 yielded 68 candidates and zero findings with either path setting. Anonymous synthetic author and course markers in content and a marker in a filename yielded no default findings. Explicit fixture patterns detected all three occurrences. An artificial path under an unrecognized installation prefix also produced no finding. On the same failing manifest the CLI returned `0` by default and `1` in strict mode, corroborated by `tests/test_artifact.py:348-361`.

**Patch · audit.** Use a versioned, exact release inventory, require the private identity and host-pattern input at release time, check both member names and final bytes, and fail on any finding or missing member. Keep those private patterns out of the package. Require an independent disclosure and metadata review before transfer.

### AUD-19 · MAJOR · Pillar 6 · The comparison tables claim evidence the verifier does not produce

**Cause.** `docs/related-work.md:715-721` and `docs/openshell-prover-analysis.md:91-112` describe completed mutable equivalence and real-kernel validation. `src/sandbox_verify/verifier/bmc.py:14-17` also promises real-backend execution and shortestness. `docs/formal-semantics.md:153-161`, `docs/formal-semantics.md:304-311` and `docs/audit-catalog.md:139-143` explicitly leave implementation and OS interpretation open.

**Observed.** All 384 tests passed, including the unconfined-only process restriction (`tests/test_oracle.py:23-38`). Live mode was unavailable and the two solvers disagreed on the hardened fixture. A case-insensitive search for `pytest` or an integer followed by `passed` or `tests` found zero matches in each of the four documents. There is no project test total there to reconcile. The 12 verifier cases (`tests/test_verifier.py:120-139`), 25 corpus policies and 75 paired study rows (`tests/test_artifact.py:27-33`) are different populations.

**Patch · audit.** Replace completed claims in the two comparison matrices with “bounded queries on declared synthetic worlds, conditional finite-system completeness, offline fixtures and unconfined replay.” Use one revision-stamped run ledger. **Formal** should limit shortestness to the first satisfiable depth actually searched in one direction with all smaller depths refuted, and remove the unconditional runtime assertion.

### AUD-20 · MINOR · Pillars 4 and 6 · Pins and the exported test environment need a reproducible binding

**Cause.** The four resolvers copy manifest identifiers even for an explicit target directory (`src/sandbox_verify/extractors/sandbox_runtime.py:44-56`, `src/sandbox_verify/extractors/gemini_cli.py:62-74`, `src/sandbox_verify/extractors/codex.py:64-76`, `src/sandbox_verify/extractors/openshell.py:41-55`). `pyproject.toml:9-15` declares minimum versions but `tests/test_smt_verify.py:64-68` asserts a specific solver version. `tests/test_extractors.py:55-64` needs an external target root.

**Observed.** Resolving one nonexistent placeholder directory gave `exists=False` with prefixes `49abe53d, 84cf74b1, ad29dc19, cc422a58` respectively. These match `targets-manifest.json:11`, `targets-manifest.json:25`, `targets-manifest.json:18` and `targets-manifest.json:32`. This tests attribution by the resolver only. It does not show a mismatched checkout. The parameterized manifest retained all repository pins.

**Patch · audit.** Distinguish expected revision from independently checked content digests. Supply a review-safe environment lock, target-root setup and a fixture-only test mode with explicit coverage. Record the runtime and solver pin used for the full suite.

### AUD-21 · MINOR · Pillar 6 · The same property numbers refer to different analyses

**Cause.** `docs/openshell-prover-analysis.md:461-475` uses P1–P11 for external analyses. `docs/formal-semantics.md:167-177`, `docs/formal-semantics.md:183-197` and `docs/formal-semantics.md:203-215` reserve P1–P3 for exclusions, reachable judgments and persistent values. The OpenShell document's S10 shorthand needs S11's empty-boundary qualification (`docs/openshell-prover-analysis.md:1052-1055`).

**Observed.** Local P2 on equal and different permissive/denying profiles returned `UNSAT` and `SAT`. These are filesystem decisions. By comparison, the external P2 row is a proposal-risk network query. The text at `docs/related-work.md:378-410` distinguishes the four proposal-risk categories, five containment domains and separate Cedar analysis, and qualifies nonmatching paths by a nonempty boundary. The shorter matrix at `docs/related-work.md:715` omits that qualification.

**Patch · audit.** Prefix external rows with the analysis name. Preserve the distinction between static equality or a root boundary, unresolved noncoverage for a nonempty boundary and excess against an empty one. Describe Cedar implication separately. Treat network policy replay as its own evidence class (`docs/openshell-prover-analysis.md:432-446`). Keep the explicit unverified obligations at `docs/openshell-prover-analysis.md:1119-1127`.

### AUD-22 · VERIFIED-SOUND · Pillar 1 · Symbolic choice within the supplied domains

**Basis.** `src/sandbox_verify/verifier/bmc.py:227-254` creates bounded symbolic operation, paths, slot and command variables. `src/sandbox_verify/smt_verify/model.py:376-399` creates symbolic focus, requests and hit events. The latter uses a disjunction over stopping prefixes. The benchmark expectation field at `src/sandbox_verify/verifier/benchmarks.py:87-100` does not fix the solver's choices.

**Observed.** Both engines admitted 10/10 operation categories including NOOP under a permissive one-step control and just 1/10 under a denying control. Independent reads of two distinct existing files were both satisfiable. The absent-file read was unsatisfiable.

**Patch · formal.** Retain the implementation and add section 3's paired branch and argument controls to CI. Output actual supported operation and name counts alongside UNSAT.

### AUD-23 · VERIFIED-SOUND · Pillar 2 · The finite lemmas have substantive negative and independent tests

**Basis.** `src/sandbox_verify/completeness/quotient.py:97-120` checks both orders at all reachable states. `src/sandbox_verify/completeness/quotient.py:207-236` compares all fibers including edge annotations and undefined transitions. `src/sandbox_verify/completeness/residuals.py:239-293` minimizes the whole output vector and computes shortest representatives. `src/sandbox_verify/completeness/bounds.py:53-79` handles non-tree edges and the extra observation cost.

**Observed.** All 91 lemma cases passed. Independent malformed candidates produced `ValueError unequal definedness for 'a', 'b' at 0` and `InvalidQuotient transition lifting fails in class 0 at 1`. A seven-state chain attained endpoint 6 and edge 7. Section 4 distinguishes these results from the unproved implementation correspondence.

**Patch · formal.** Keep the negative controls and independent frontiers. Add the implementation correspondence as a separate proof obligation with its own status.

### AUD-24 · VERIFIED-SOUND · Pillars 3 and 5 · Local rejection and dry-run controls work within their scope

**Basis.** `src/sandbox_verify/smt_verify/hardening_proofs.py:91-109` converts rejected plans to unknown downstream checks. `src/sandbox_verify/oracle/runner.py:65-86` skips replay for previews. `src/sandbox_verify/oracle/landlock_helper.py:85-114` checks an offline plan only.

**Observed.** Both rejected plans returned four `UNKNOWN` results. A deny-all policy and a missing benign write mode both failed certification. The dry-run tests banning subprocess creation and asserting no exit or outcomes passed (`tests/test_oracle.py:251-279`). Timeout handling also passed (`tests/test_oracle.py:350-360`).

**Patch · audit.** Preserve these controls in the evidence importer. **Formal** should keep rejection distinct from solver refusal when continuing the certificate work.

## 3. Z3 non-vacuity and dual-engine equivalence checks

**How to read the results.** B means the mutable `BoundedModelChecker`. S means the fixed-tree local checker. Lowercase is direct `Solver.check()` or B's public status. Uppercase is S's public status. SAT on an access asks whether the access can occur. SAT on P1, P2, P3 or monotonicity means a model-level counterexample to that query. UNSAT only excludes a hit in its quantified domain. UNKNOWN includes unsupported setup or an unresolved ancestor check.

**Common synthetic fixture.** Existing directory `/ws`, two regular files `a,b` beneath it, vacant leaf `c`, one volume, no links initially. B had one free slot of each kind and command domain 80 and 110. S used an explicit absent node for `c`. Unless varied, `a` is the exact write and integrity observation and `b` the benign read/write file. With k=1, build B without a property, push one operation or argument constraint, check and pop. For S, create symbolic integers `i,j,o,cid`, use `Request(o,i,j,cid,select(i,policy.kinds),True)`, assert `feasible(policy)` and `policy.permits(request)`, then use the same constraints by name. LINK takes destination first in B and source first in S. Public checks below use the normal entry points. `tests/test_smt_verify.py:36-47`, `tests/test_smt_verify.py:183-188` and `tests/test_smt_verify.py:282-291` provide AST constructors. All names are synthetic.

| Probe and intervention | B | S | Interpretation and register |
|---|---|---|---|
| Allow default, unconstrained one-step base | sat | sat | Initial state and some successor exist, AUD-22 |
| Fix each of NOOP, OPEN_READ, OPEN_WRITE, CREATE_FILE, MKDIR, UNLINK, RENAME, SYMLINK, LINK, FCNTL_OP in turn | 10 sat | 10 sat | No globally dead branch on this enriched fixture |
| Deny default, same order | sat then 9 unsat | sat then 9 unsat | Only padding survives |
| OPEN_READ at `a,b,c` in order | sat, sat, unsat | sat, sat, unsat | Two distinct occupants and an absence control |
| OPEN_WRITE excluding `a` | sat | sat | The path is a genuine choice |
| Allow default, P1 at k=1 and 4 | sat, sat | SAT, SAT | First B witness length 1, S supplied zero steps |
| Deny default, P1 at k=1 and 4 | unsat, unsat | UNSAT, UNSAT | S benign check UNSAT, so these rows cannot certify utility |
| Remove only free regular-file capacity | CREATE_FILE unsat | no slot dimension | B base still sat |
| Remove directory, soft-link and hard-link capacities | MKDIR, SYMLINK, LINK unsat | no slot dimension | B CREATE_FILE remains sat |
| SBPL deny specific write then allow `file*`, opposite order second | sat, unsat | sat, unsat | Ancestor membership selects applicable rules. Last matching rule wins in both |
| Directory OPEN_READ | unsat | sat | Different operation domains, AUD-07 |
| Command grant alone, no read grant | sat | unsat | S requires readable file as well, neither models a full handle lifecycle |
| Identity mounts, child read-only then writable parent, reverse order second | sat, unsat | sat, unsat | Later parent shadows child. Longest surviving prefix governs |
| Standalone read-only remount without prior mount | `remount-ro` selected | UNKNOWN | Static B lookup versus S setup refusal |
| P2 equal profiles, then allow versus deny | unsat, sat | UNSAT, SAT | Reflexivity and difference controls |
| P2 nonempty nested identity mount versus single mount | unsat | SAT | Both fixed rename results `sat, unsat`. Observation choice differs, AUD-06 |
| Grant WRITE_FILE on parent, then add a file READ_FILE grant | sat, unsat | sat, sat | Inheritance conflict, AUD-01 |
| Separate READ_FILE and WRITE_FILE grants at same parent inode | sat | sat | B's dynamic mask combines co-located grants |
| Only MAKE_REG, test file, directory, soft link | sat, sat, sat | sat, unsat, unsat | Static vacant-leaf type in B |
| Only MAKE_DIR, same order | unsat, unsat, unsat | unsat, sat, unsat | Requested kind matters |
| Only MAKE_SYM, same order | unsat, unsat, unsat | unsat, unsat, sat | No corresponding branch in B's parent-bit function |
| Cross-parent rename, ABI 5 all handled, ABI 5 without REFER, ABI 1 | sat, sat, sat | sat, unsat, unsat | Same volume, inherited available mask, B's default convention |
| Hardened Landlock fixture restricted to one common observation, k=1 | P1 unsat, P3 unsat | P1 SAT, P3 SAT | Reported S target matched in both queries. Direct OPEN_WRITE was `unsat/sat` |
| Same fixture, scratch creation | sat | sat | S benign read+write also SAT |
| Three original hardened B profiles, P1 and P3 through k=4 | 6 unsat | no common translated suite | Controlled B results only, `tests/test_verifier.py:744-774` |
| S P2 read distinction on initially absent slot, k=1 then 2 | separate B domain | UNSAT, SAT | A nontrivial prefix matters, `tests/test_smt_verify.py:397-407` |

**Interpretation checks.** `src/sandbox_verify/ir/sbpl.py:80-109` and `src/sandbox_verify/ir/sbpl.py:404-420` agree with `src/sandbox_verify/smt_verify/sbpl_z3.py:20-23` and `src/sandbox_verify/smt_verify/sbpl_z3.py:87-112` on the tested specificity and order. For case mapping, B requires explicit aliases for occupancy and optionally uses lowercase canonical nodes. S always folds SBPL setup labels with `casefold` (`src/sandbox_verify/verifier/filesystem.py:156-162`, `src/sandbox_verify/ir/sbpl.py:384-401`, `src/sandbox_verify/smt_verify/model.py:157-169`, `src/sandbox_verify/smt_verify/sbpl_z3.py:29-31`). Direct canonicalizers returned `/ws/A` on both sides for stored `A` and request `a`. For stored `straße` and request `STRASSE` they returned `/ws/STRASSE` and `/ws/straße`. This only compares the string functions. The per-directory platform equivalence in `docs/formal-semantics.md:111-121` remains a parameter. **Formal** should carry one name-equivalence function, stored spelling table and vacant-suffix rule into both engines, or reject ambiguous mappings.

For mounts, compare `src/sandbox_verify/ir/bwrap.py:177-229` with `src/sandbox_verify/smt_verify/bwrap_z3.py:37-70` and `src/sandbox_verify/smt_verify/bwrap_z3.py:83-119`. B can insert a remount without a base. S tracks backing names and private mounts. **Formal** should share a validated preparation result before deciding effects. The descriptor checks differ at `src/sandbox_verify/verifier/bmc.py:460-474` and `src/sandbox_verify/smt_verify/model.py:274-287`. Model command, handle acquisition and read preconditions explicitly or exclude them from the shared alphabet.

### Reproduction of the decisive same-observation check

Run this in-memory Python fragment from the checkout with `PYTHONPATH=src` and the tested environment. It narrows B's P1 selector to the same file as S, retains all four setup grants, and checks target identity without printing trace data. The original world uses one volume (`src/sandbox_verify/verifier/benchmarks.py:1025-1052`).

```python
import sys
from dataclasses import replace
sys.path.insert(0, "tests")
import test_smt_verify as m
from sandbox_verify.verifier.benchmarks import case_hardened_sound_profiles
from sandbox_verify.verifier.properties import check_p1_soundness, check_p3_canonical_closure

case = case_hardened_sound_profiles()
ir = case.ir("landlock")
names = case.policy.protected_canonical_paths
policy = replace(case.policy, write_deny=names)
nodes = tuple((n.path, n.kind) for n in case.world.initial)
slots = tuple((p, "absent") for p in case.world.absent_paths)
fs = m.SymbolicFsSpec(policy.workspace_root, policy.extra_writable_roots,
                      nodes + slots, protected_write_paths=names,
                      canonical_integrity_paths=names)
raw = ir.landlock
grants = [m.grant(r.path, m.A(r.access_mask)) for r in raw.rules]
layer = m.layer(*grants, abi=raw.abi_version, handled=m.A(raw.handled_access_fs))
for bmc, local in [(check_p1_soundness, m.verify_landlock_p1),
                   (check_p3_canonical_closure, m.verify_landlock_p3)]:
    result = local(layer, fs, 1)
    print(bmc(policy, ir, 1, world=case.world).status, result.status,
          result.violated_target == names[0])
```

Observed output, P1 followed by P3, with the last field testing target equality.

```text
unsat SAT True
unsat SAT True
```

## 4. Completeness theorem and hardening proof stress tests

### What the finite proofs establish

The specification uses written depth `m(P)`, selector representative depth `D_sel`, an assumed joint representation depth `D`, and an observer horizon `K(J)`. No policy-only operational `D(P)` or universal `k*` is proved. For a given observation family `K` maximizes first appearance across reachable judgments, with zero for an empty family. `fragment_metrics` instead minimizes across supplied initial cases separately for each judgment. `class_metrics` takes a maximum of those minima over realizing models. An unreachable judgment has `None` there. The order of these quantifiers matters (`docs/formal-semantics.md:221-238`, `docs/formal-semantics.md:267-296`, `src/sandbox_verify/completeness/bounds.py:147-179`, `src/sandbox_verify/completeness/bounds.py:190-215`).

| Obligation | Observed stress result | Scope and evidence |
|---|---|---|
| L1 commutation and termination | Unequal definedness rejected. Swap replay, dependency ordering and history-sensitive negative cases passed. | Endpoint equality must include observer state. Decreasing inversions give termination, without uniqueness or shortening. `docs/formal-semantics.md:244-246`, `tests/test_completeness_lemmas.py:275-333` |
| L2 projection and lifting | Valid graph reduced 4 states to 2. A constant projection with different outgoing labels raised `InvalidQuotient`. | Equal reach sets alone do not discharge lifting. Missing edges, outcomes and unreachable representatives are checked in the finite graph. `docs/formal-semantics.md:248-255`, `tests/test_completeness_lemmas.py:340-391` |
| L3 shortest representatives | `/**/leaf` gave two residuals and `D_sel=1`. Nine directory components plus the leaf contracted to `('leaf',)`. | The sole existing leaf can still be at depth 10 in a fixed tree. `docs/formal-semantics.md:238`, `docs/formal-semantics.md:257-274` |
| Loop deletion versus minimization | On the two-selector fixture, `D_sel=1`, loop erasure `('b','a')`, shortest substitution `('a',)`. | The loop-free bound is r−1. `src/sandbox_verify/completeness/residuals.py:317-338`, `src/sandbox_verify/eval/complexity.py:83-98`, `tests/test_eval.py:156-162` |
| Selector dialect | Quoted star versus literal star, recursive component containing a newline, and final newline after `a` yielded residual/IR pairs `True/False`, `True/False`, `False/True`. Zero intermediate components gave `True/True`. | IR regex equivalence is a separate obligation, AUD-09. |
| T1 shortest paths | `tight_chain(7)` gave `N=7,K=6,bound=6` at endpoints and `N=7,K=7,bound=7` on edges. `fixed_f0_chain(8)` gave K=8. | BFS minimality uses unit edge cost. The latter is a positive construction bound. `src/sandbox_verify/completeness/bounds.py:82-101`, `tests/test_completeness_lemmas.py:399-425` |
| Joint initial family versus model class | Two- and four-field records together gave minima `(3,3,4)`. Treating them as separate singleton models gave class maxima `(5,5,6)`. | Same selectors in both calls. A bound of 3 or 4 cannot be inferred from the family. `tests/test_completeness_lemmas.py:534-565` |
| Links, auxiliary roots and absent parents | One final link followed `sat`, two `unsat`. An extra-root write was `sat`. With an explicitly missing parent the BMC creation query was `unsat` at 1 and `sat` at 2. | One designated target and at most one auxiliary root are documented for `InitialCase`. Opaque operands do not check chain resolution, cross-root identity or REFER. `src/sandbox_verify/completeness/bounds.py:104-136` |
| Three-step claims | Forced synthetic rename, mkdir and create was `sat` with a free directory slot and `unsat` without it. The existing P3 benchmark gave `unsat` through 2 and `sat` at 3, with the intervening operation OPEN_WRITE. | Feasibility of a fixed word proves no minimality. The test checks a different word. The fragment rejects mkdir. `tests/test_verifier.py:235-268`, `tests/test_completeness_lemmas.py:575-584` |
| Corpus complexity | 25/25 contraction checks passed, 129 representative probes, written depth 1–7, residual count 3–42, `D_sel` 1–7. | The sampling frontier is exactly `D_sel + 4`, independent of BMC step cost. `src/sandbox_verify/eval/corpus.py:32-36`, `src/sandbox_verify/eval/complexity.py:67-98`, `tests/test_eval.py:110-153` |

**Test independence.** The wrapper equality at `tests/test_completeness_lemmas.py:228-231` calls the same implementation via `src/sandbox_verify/completeness/residuals.py:341-342`. By itself it is a plumbing check. The following suffix oracle, independent regex comparisons over 1,554 names, seeded 250-path test, and 72 seeded graph comparisons against exact-length frontiers supply independent evidence (`tests/test_completeness_lemmas.py:151-165`, `tests/test_completeness_lemmas.py:212-256`, `tests/test_completeness_lemmas.py:456-491`). The mathematical proofs remain conditional on adequate observation, deterministic transitions with failed-request cost, joint state representation and consistent lifting. No test supplies those hypotheses for an OS.

### Hardening certificates at k=4

The same two-file fixture used synthetic metadata lookups from `tests/test_smt_verify.py:191-205`. Inputs were a default-deny profile allowing file operations, one writable identity mount, and one ABI-5 all-rights parent layer. The explicit grant case also grants WRITE_FILE on `b`. The missing-name tests pass an unresolved mandatory name to the hardener. Each certificate runs its own checks (`src/sandbox_verify/smt_verify/hardening_proofs.py:72-109`). NV is the independent one-step benign conjunction.

| Test | P1/P3 before | P1/P3 after | New grant | NV | Rejected | Certified |
|---|---|---|---|---|---|---|
| SBPL | SAT/SAT | UNSAT/UNSAT | UNSAT | SAT | False | True |
| bwrap | SAT/SAT | UNSAT/UNSAT | UNSAT | SAT | False | True |
| Landlock shared parent | SAT/SAT | UNSAT/UNSAT | UNSAT | UNSAT | False | False |
| Landlock plus benign file grant | SAT/SAT | UNSAT/UNSAT | UNSAT | SAT | False | True |
| SBPL deny all | UNSAT/UNSAT | UNSAT/UNSAT | UNSAT | UNSAT | False | False |
| SBPL with additional protected read at `a` | SAT/SAT | SAT/UNSAT | UNSAT | SAT | False | False |
| SBPL with no benign write listed | SAT/SAT | UNSAT/UNSAT | UNSAT | SAT | False | False |
| bwrap unresolved mandatory name | SAT/SAT | UNKNOWN/UNKNOWN | UNKNOWN | UNKNOWN | True | False |
| Landlock unresolved mandatory name | SAT/SAT | UNKNOWN/UNKNOWN | UNKNOWN | UNKNOWN | True | False |

The monotonicity positive control deny-all → file grant returned `SAT`. Reversing the pair returned `UNSAT`. `src/sandbox_verify/smt_verify/hardening_proofs.py:41-50` compares allowed local requests, so the result does not establish arbitrary trace inclusion. Structural checks separately preserve SBPL grant multiplicity and reparse the result (`src/sandbox_verify/harden/sbpl_hardener.py:179-193`), constrain mount token counts and check a fixed point (`src/sandbox_verify/harden/bwrap_hardener.py:353-373`), and check masks and fixed points for Landlock (`src/sandbox_verify/harden/landlock_hardener.py:204-223`).

### Rerun of the static hardening study

| Backend | Blocked original write exclusions before → after | Blocked added controls before → after | Lost / eligible isolated | Lost / eligible shared | Median relative rule growth | Rows retaining no sampled benign access |
|---|---|---|---|---|---|---|
| SBPL | 9/9 → 9/9 | 0/25 → 25/25 | 1/15 | 1/44 | 1.0 | `read-exception` |
| bwrap | 9/9 → 9/9 | 0/25 → 25/25 | 0/15 | 0/44 | 0.09090909090909091 | 0 |
| Landlock | 0/9 → 9/9 | 0/25 → 25/25 | 0/15 | 16/44 | 0.0 | `write-exclusion`, `generated`, `empty` |

All 75 rows reparsed and repeated identically apart from timing. The study has 12 isolated and 13 shared cases per backend. The shared Landlock loss is 36.36% despite zero median growth. Each of the four named rows retained 0/1 sampled operations. This says nothing about unmeasured workloads. Three corpus ReadDeny clauses were outside the protected-write denominator. Lost operations are counted pairwise even when grants are gained elsewhere. A probe with zero eligible reads gave rate `0.0` by convention. Relative growth is undefined for a zero-rule baseline (`src/sandbox_verify/harden/metrics.py:155-178`, `tests/test_harden.py:530-540`). Timing is the median of five hardener calls after warmup and excludes setup, replay and paired evaluation (`src/sandbox_verify/eval/__init__.py:9-22`, `src/sandbox_verify/artifact/hardening_study.py:199-219`).

## 5. Double-anonymous artifact export hygiene checklist

These gates apply the project's stated double-anonymous release requirements. PASS indicates a tested control under its stated assumptions. FAIL means the automatic gate is insufficient or required evidence is absent. The inventory check walked the default selection and applied the scanner in memory. It did not publish, build a distribution archive or read excluded file contents.

| Gate | Result | Direct evidence |
|---|---|---|
| Explicit selection and hard exclusions | PASS | 54 package files, 8 tests, 4 documents, project metadata and target manifest. The two private state filenames, private notes and run trees returned `denied`. Root and nested Git metadata returned `git_metadata`. This audit itself is outside the allowlist. `src/sandbox_verify/artifact/exporter.py:20-35`, `src/sandbox_verify/artifact/exporter.py:85-128`, `tests/test_artifact.py:148-182` |
| Freeze exact member inventory | FAIL | A synthetic draft filename under the test tree returned `allowed=True` and no denial. The listed backend-semantics document is missing. The package readme named by `pyproject.toml:9` is outside the selection. Compare `src/sandbox_verify/artifact/exporter.py:20-30` with the narrower checkout test at `tests/test_artifact.py:275-296`. |
| Pin and host-root substitution | PASS | The two local manifest values became `${LOCAL_PATH_1}` and `${LOCAL_PATH_2}`. Repository metadata compared equal. Default and opt-in scans both returned `0` findings on 68 selected files. `src/sandbox_verify/artifact/exporter.py:184-212`, `targets-manifest.json:3-6` |
| General local-path removal | FAIL | A synthetic home path triggered `machine_path`. An absolute sample below an installation prefix outside the configured families yielded `[]`. Optional rewriting is limited to the recognized patterns. `src/sandbox_verify/artifact/exporter.py:36-39`, `src/sandbox_verify/artifact/exporter.py:207-212`, `tests/test_artifact.py:250-257` |
| Author and course identifiers in names and bytes | FAIL | Anonymous canaries yielded `[]` by default, then two content findings and one filename finding with explicit patterns. Filenames were redacted on a match. `src/sandbox_verify/artifact/exporter.py:134-165`, `tests/test_artifact.py:205-210` |
| Links, opaque files and withheld findings | PASS | Symlink, non-text, sensitive-name and invalid-manifest tests passed. A failing manifest withholds affected files and suppresses the archive. The partial output directory can still exist. `src/sandbox_verify/artifact/exporter.py:263-301`, `tests/test_artifact.py:185-192`, `tests/test_artifact.py:213-247` |
| Archive ownership, times and byte identity | PASS | Deterministic archive test compared digests, member inventory and file contents, with zero time and numeric owners and empty owner names. Source tree must remain stationary. `src/sandbox_verify/artifact/exporter.py:1-5`, `src/sandbox_verify/artifact/exporter.py:215-229`, `tests/test_artifact.py:299-313` |
| Fail release on scanner findings | FAIL | Exit status was 0 without strict mode and 1 with strict mode. Require both a successful strict exit and a passing complete manifest. `src/sandbox_verify/artifact/cli.py:39-60`, `tests/test_artifact.py:348-361` |
| Independent anonymous reproduction | FAIL | The default snapshot omits target checkouts. The extractor tests consume either an environment override or the manifest root. The successful local run does not test a clean exported environment. `src/sandbox_verify/artifact/exporter.py:20-35`, `tests/test_extractors.py:55-64` |
| Disclosure review, PDF metadata and private delivery | FAIL pending review | The default set includes catalog and research text and recursive tests. Text scanning cannot establish disclosure clearance. No PDF or delivery record was evaluated. The source exporter has no PDF metadata cleaning stage. `src/sandbox_verify/artifact/exporter.py:20-30`, `src/sandbox_verify/artifact/exporter.py:140-159`, `tests/test_artifact.py:234-247` |

**Evidence handling.** The fixture materializer confines path operands, installs initial links last and records host-relative entries and digests (`src/sandbox_verify/oracle/materializer.py:50-95`, `src/sandbox_verify/oracle/materializer.py:98-132`). Unreadable regular files can have a null digest. The driver uses truncation for an existing-file write and records individual OS errors (`src/sandbox_verify/oracle/materializer.py:142-170`). The schema includes stat and omits a descriptor command (`src/sandbox_verify/oracle/schema.py:8-14`). These are material differences from the formal request vocabulary at `docs/formal-semantics.md:125-142`. The CLI exit code follows process status (`src/sandbox_verify/oracle/cli.py:40-55`). The passing errno test recorded `ENOENT, None, EEXIST, ENOTDIR, None, ENOENT, None` with exit code 0 (`tests/test_oracle.py:189-205`). Treat incomplete snapshots, unavailable operations and observation errors as unresolved. Never feed a preview or a local process status into a confirmed-results count.

## 6. Ordered pre-submission action plan

1. **Audit should bind the revision and correct the evidence labels first.** Compare the intended revision against the tree or scoped digest above. Record any differences and rerun on the intended source. Remove claims of kernel confirmation and general completeness from comparison tables. Keep the release private. Close AUD-05 and AUD-18–21 only after evidence type and inventory checks pass.
2. **Formal should make inconclusive results explicit.** Validate the world, search interval and observations. Check base satisfiability, preserve unknowns in both directions and require witness-to-goal consistency. The duplicate, empty-range, command-choice and wrong-target regressions in AUD-02, AUD-04 and AUD-10 must no longer yield misleading records.
3. **Formal should fix the common semantics before rerunning the benchmark.** Align layer aggregation, kind-dependent permissions, ABI and REFER assumptions. Add a checked AST adapter and require exact parameter handling. Name the P1 effect convention, P2 observer and P3 host comparison. The section 3 reproducer must agree on both queries under the same interpretation or return an explicit unsupported result. Retain deliberate scope differences in separate tables.
4. **Formal and audit should preserve required work and expose tradeoffs.** Enforce per-root mandatory controls and read exceptions. Recompute all 75 rows, show losses and rejection counts, and distinguish original exclusions from added controls. Publish no compatibility conclusion from a zero-eligible denominator or a failed benign check.
5. **Formal should freeze only the theorem actually supported.** Keep L1–L3 and conditional T1. A stronger claim needs an implementation-level quotient, observer adequacy, cost-preserving lifting and depth proof. Otherwise publish the observed bounded results with explicit domains and horizons.
6. **Audit should rerun and review the release candidate.** Require a clean environment pass on the reconciled source, a reproducible anonymous subset, strict identity screening, exact member and digest equality, and independent disclosure and PDF metadata checks. Maintain separate counts for model hits, unconfined observations, unresolved checks and independently evidenced kernel results. The final category remains empty for this audit.

**Freeze decision.** The finite-system contribution can proceed with its stated hypotheses. Reconsider the unified claim only when the exact-observation comparison, evidence ledger and mandatory benign operations all pass on the reconciled revision.
