# Formal verification and artifact reproduction

This index covers the `rl/trunk` snapshot at `3bc2e53` with the standalone Landlock
change described below. **The offline checks compare mathematical models on
declared inputs.** A kernel claim requires a separate host transcript.

## What the results mean

[The source specification](formal-semantics.md) §§2–4 defines
$P=(W,W_w,T,B_R,A_R,D_R,A_W,D_W,G,H,\Phi)$. Workspace and auxiliary roots
set the scope. Read exceptions override overlapping read exclusions. Write
exclusions and protected selectors override write grants. $H$ selects host
observations, and $\Phi$ constrains the request context.

| Property | Formal question | What to check in an experiment |
| --- | --- | --- |
| P1 · soundness | Do successful effects avoid the effective read and write exclusions? | Record which exclusions match. Full refinement additionally requires permission for every effect and context. |
| P2 · equivalence | Do both prepared programs reach the same workspace judgments at the chosen horizon? | Fix the common alphabet, projection and step cost. Check both directions and each claimed horizon. |
| P3 · persistent integrity | At normal termination, does every present protected host value equal its original value? | Deletion alone falls outside this predicate. The bounded checks use identity and possible modification as proxies for host values after teardown. |

**Reading a verdict.** For a violation query, SAT supplies a model witness.
UNSAT excludes witnesses within the encoded world, observations and interval.
Check setup, nonempty coverage and separate benign read and write controls.
For a reachability control, SAT means the requested action is possible.
Keep UNKNOWN, unsupported inputs and preparation failures separate from UNSAT.

### Proof map

| Source | Result and scope |
| --- | --- |
| [Source §5.2](formal-semantics.md) | **L1** commutes independent adjacent requests without shortening the trace. **L2** preserves reachable judgments when observations and labeled successor classes agree. **L3** contracts equal selector residuals, giving shortest representatives of depth at most $r-1$ for $r$ residual vectors. Extending L3 to an entire filesystem requires a lifting argument. |
| Source §5.3 | **T1** fixes the initial snapshot. With an L2 quotient of $N$ reachable states and a consistent depth-$D$ representation, a reachable endpoint has a witness of length at most $N-1$. The bound depends on the quotient. |
| [Backend §§2–5](backend-semantics.md) | The POSIX model separates resolution, authorization and state changes for nine operations. SBPL uses the last matching covering rule. The `bwrap` model prepares an ordered mount view and checks visibility, mutability and mount identity. Landlock attaches grants to setup inodes and combines them along current ancestors. |
| Backend §§6.3–6.7 | **T2** quantifies existentially over both $F_0$ and the trace for **one target**. Under the six model assumptions and H1–H5, E1 contracts the snapshot to depth at most $D_{\rm sel}+2$ and E2 compresses the trace. The stated tight bound is $k^\star=4$. A fixed-world search at depth four does not discharge these hypotheses. |
| Backend §7 and [the hardening catalog](audit-catalog.md) §4.2 | The 29 numbered entries (7.1–7.29) include definitions, lemmas and theorems. Table 7.B maps N1–N8 to passes. Theorems 7.13, 7.19 and 7.23 establish backend invariants. Theorem 7.27 combines them for P1 and P3 at every finite length under the side conditions. Proposition 7.29 leaves P2 as a separate obligation. |
| Backend §8 | Table 8.A lists assumptions on canonicalization, atomicity, order, mount visibility, inheritance and REFER. Table 8.B requires reachability, quotient and contraction closure, plan locality and depth-based budgets. Table 8.C covers preparation, coverage and backend conditions, including separate descriptor controls where needed. Table 8.D records which conclusions depend on each assumption. |

The tests exercise finite instances of these arguments. The unbounded results
are mathematical proofs in the specification. Their application to an
implementation requires evidence for the stated premises.

## Source and test index

The 11 entries in [the source directory](../src/sandbox_verify/) comprise nine
subpackages, the package initializer and one integration module. Counts include
comments and blank lines in all 59 Python files, including initializers. Each
test name is relative to [the test directory](../tests/).

| Entry | Files | Lines | Role | Main tests |
| --- | ---: | ---: | --- | --- |
| `__init__.py` | 1 | 90 | Public policy and profile types | `test_verifier.py` (imports) |
| `extractors/` | 9 | 4,554 | Parse backend syntax into typed trees with setup metadata | `test_extractors.py` |
| `ir/` | 6 | 1,647 | Source predicates, static profiles and JSON interchange | `test_ir_landlock_parity.py`, `test_verifier.py` |
| `verifier/` | 6 | 3,633 | Z3 bounded model checking on a mutable tree with inode identities | `test_verifier.py`, `test_adversarial_audit.py` |
| `smt_verify/` | 6 | 947 | Independent AST queries on a local entry with an ancestor stability check | `test_smt_verify.py`, `test_ir_landlock_parity.py` |
| `completeness/` | 4 | 840 | Residual automata, quotients and finite reachability horizons | `test_completeness_lemmas.py` |
| `harden/` | 6 | 1,172 | Defensive transformations, diagnostics and usability controls | `test_harden.py`, `test_adversarial_audit.py` |
| `pipeline.py` | 1 | 3,598 | Lower ASTs to the IR and assemble verification reports | `test_e2e_discovery.py` (lowering bridge) |
| `eval/` | 6 | 828 | Synthetic policies, complexity, parser measurements and tables | `test_eval.py` |
| `artifact/` | 4 | 693 | Paired hardening study, allowlist, hygiene scan and archive | `test_artifact.py`, `test_adversarial_audit.py` |
| `oracle/` | 10 | 3,192 | Fixture preparation, observation schema and host adapters | `test_oracle.py`, `test_oracle_live_harness.py` |
| **Total** | **59** | **21,194** | | |

## Wave 4 remediation ledger

The [audit and its two addenda](wave4-adversarial-audit.md) describe successive
snapshots. The test functions below are in [the cross-family suite](../tests/test_adversarial_audit.py)
unless linked separately. Revision identifiers refer to the source history.
The standalone change has no commit in this snapshot, so its row gives the
Git blob prefix of the [updated source](../src/sandbox_verify/ir/landlock.py).

| Item | Revision | Regression evidence | Remaining limit |
| --- | --- | --- | --- |
| D1 / AUD-04 | `58dec38c` | `test_p2_unknown_aggregation_record` checks SAT precedence and propagation of either UNKNOWN. | Injected verdicts test the reducer. Two UNSAT directions are required for agreement. |
| D2 | `58dec38c` | `test_empty_search_interval_record` rejects invalid intervals and exercises depth zero. | The initial state needs explicit inclusion. |
| D3 | `58dec38c` | `test_implicit_parent_construction_record` checks missing ancestors and conflicting declarations. | The world still bounds the available names. |
| D4 | `58dec38c` | `test_link_write_witness_identity_record` distinguishes the lookup path from the modified inode. | Identity alone cannot recover host bytes. |
| AUD-01 | `3bc2e53` | `test_aud01_parent_write_survives_child_read`, `test_aud01_hardened_grants_agree_on_the_same_observations` | One prepared layer and comparable observations. |
| AUD-02 | `58dec38c`, `3bc2e53` | D2–D3 plus `test_aud02_initial_constraints_checked_before_search` and `test_aud02_reject_empty_and_partially_mapped_p3` | Check the P1 empty-coverage label independently. |
| AUD-03 | `3bc2e53` | `test_aud03_clean_rename_changes_binding_and_hits_both_goals` checks both endpoints and replacement. | The local model requires a vacant transfer destination. |
| AUD-08 | `3bc2e53` | `test_aud08_creation_uses_requested_kind`, `test_aud08_refer_for_both_transfers` | ABI 1–5 model. Both solvers reject cross-directory moves with unavailable or unhandled REFER. |
| AUD-09 | `3bc2e53` | `test_aud09_globs_agree_with_residuals`, `test_aud09_read_exception_is_not_a_write_exception` | Applies to the specified selector dialect. |
| AUD-10 | `58dec38c`, `3bc2e53` | D4 plus `test_aud10_exact_witness_target_and_step` and `test_aud10_replay_rejects_corrupt_step_and_observation` | Replay checks the decoded model. Host execution requires separate evidence. |
| AUD-15 | `3bc2e53` | [Parser tests](../tests/test_extractors.py) `test_aud15_parameter_vectors_keep_each_binding` and `test_aud15_unknown_flags_preserve_mounts_and_command` | Retained unknown syntax requires review. |
| `ir/landlock.py` | Blob `2bd16761ee5b` over `3bc2e53` | [Parity tests](../tests/test_ir_landlock_parity.py) `test_additive_file_access`, `test_absent_rule_stays_dropped_after_creation`, `test_refer_inherits_parent_and_compares_sets`, `test_unhandled_refer_mode` | Static setup paths only. The mutable model follows current edges. |

### Landlock agreement domain

For one prepared layer, the static mask is the bitwise OR of **all installed
ancestor-or-self rules**. Equal-path rules combine, missing targets contribute
zero and `nearest_rule` is a lookup only. The helper returns the raw mask.
Decisions project onto handled rights. With REFER handled, both parents must
grant it and the destination's handled mask must be a subset of the source's.
Creation and removal permissions are independent prerequisites.

The parity tests supply raw grants directly so that lowering cannot hide a
missing union. They check that a parent write and a child read both remain
reachable, then compare a two-step create/read observation and pinned renames.
For unhandled REFER, `exdev` matches both solvers. The standalone
`unrestricted` option allows the cross-directory check and can represent
an omitted layer. Neither engine treats that option as an override for a
prepared layer. Comparisons assume compatible ABI masks and object kinds.

## Reproduce the offline checks

Run from the source root in a prepared environment. [Project metadata](../pyproject.toml)
requires Python 3.11+, Z3 solver 4.12+ and pytest 8+ for development. The
reference run used Python 3.13.14, `z3-solver` 5.5.0.0 and pytest 9.2.0.
Set up one shell with a fresh output directory outside the source tree.

```sh
export PYTHONPATH=src PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
```

Each line below is an independent check. The first runs the three-engine
regressions. The next two exercise the proof examples and the audit. The last
two inspect the pipeline interface and check its lowering functions on fixtures.

```sh
python -m pytest -v tests/test_ir_landlock_parity.py tests/test_verifier.py tests/test_smt_verify.py
python -m pytest -q tests/test_completeness_lemmas.py tests/test_harden.py
python -m pytest -q tests/test_adversarial_audit.py
python -m sandbox_verify.pipeline --help
python -m pytest -q tests/test_e2e_discovery.py::TestASTToIRLoweringBridge
```

The evaluation covers 25 synthetic policies and 12 parser measurements. The
study pairs the 25 policies with three backends for 75 rows. Use the saved
JSON to regenerate tables without repeating timing measurements.

```sh
python -m sandbox_verify.eval.cli --out-dir "$out/eval" --format all
python -m sandbox_verify.eval.cli --from-json "$out/eval/eval-report.json" --out-dir "$out/replay"
python -m sandbox_verify.artifact.cli study --out-dir "$out/study"
python -m sandbox_verify.artifact.cli export --source . --out-dir "$out/review" --tarball "$out/review.tar.gz" --strict
```

**Archive check.** Inspect `review/export-manifest.json` for `passed`, file
sizes, SHA-256 digests and hygiene findings. The manifest stays outside the
archive. Strict mode exits with status 1 and withholds the archive on findings.
At this snapshot both archive audit cases flag a machine-path prefix in a
negative assertion in `tests/test_e2e_discovery.py` at line 515. The default
[allowlist](../src/sandbox_verify/artifact/exporter.py) omits this index and the
Wave 4 report. Review membership, attribution and disclosure scope before release.

**Oracle dry run.** This single-case input checks fixture preparation and
argument construction for a synthetic read.

```sh
cat > "$out/case.json" <<'JSON'
{
  "case_id": "read-control", "description": "Read a fixture file",
  "initial_entries": [{"path": "{WS}/item", "kind": "file", "content": "sample"}],
  "steps": [{"op": "open_read", "path": "{WS}/item"}],
  "backend_spec": {"backend": "landlock", "landlock_config": {
    "abi": 5, "handled_access_fs": ["READ_FILE"],
    "rules": [{"path": "{WS}", "allowed_access": ["READ_FILE"]}]
  }}
}
JSON
python -m sandbox_verify.oracle.live_cli --batch "$out/case.json" --mode dry_run --out "$out/dry.json"
```

Expect `mode=dry_run`, one dry run, zero executions and no step outcomes.
Keep raw reports private because rendered commands may contain host paths.
A kernel result requires a transcript from the relevant host recording the OS,
kernel and ABI, prepared profile, initial fixture, per-step outcomes, controls
and final host observations. Cross-platform claims require comparable evidence
from both hosts.
