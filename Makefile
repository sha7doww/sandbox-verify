# Top-level reproduction shortcuts for SandCert
PYTHON ?= $(shell if [ -x .venv/bin/python ]; then echo .venv/bin/python; else command -v python3; fi)

OFFLINE_TESTS := \
	tests/test_adversarial_audit.py \
	tests/test_artifact.py \
	tests/test_ast_ir_translation_validation.py \
	tests/test_aud05_evidence_channel.py \
	tests/test_completeness_lemmas.py \
	tests/test_corpus_scale.py \
	tests/test_eval.py \
	tests/test_exhibits.py \
	tests/test_harden.py \
	tests/test_ir_landlock_parity.py \
	tests/test_oracle.py \
	tests/test_release_binding.py \
	tests/test_scale_eval.py \
	tests/test_smt_verify.py \
	tests/test_stage2_adversarial_audit.py \
	tests/test_verifier.py

.PHONY: help reproduce reproduce-full demo test test-full figures paper verify-digest

help:
	@echo "Targets:"
	@echo "  make reproduce       One-command verification (digest + demo + 1,035 offline tests + figures/Table 6)"
	@echo "  make reproduce-full  Same as reproduce, plus test_auto_loop.py (1,079 offline tests total)"
	@echo "  make demo            Run quick quotient + Z3 BMC + 75-row hardening study demo"
	@echo "  make test            Run 1,035 fast self-contained offline regression tests"
	@echo "  make test-full       Run all 1,079 self-contained offline regression tests"
	@echo "  make figures         Regenerate Figures 1, 3, 4 and Table 6 from bundled data"
	@echo "  make paper           Compile 20-page PDF from paper-scaffold/ and check warnings"
	@echo "  make verify-digest   Verify content-addressed SHA-256 export digest"

reproduce:
	./reproduce.sh

reproduce-full:
	./reproduce.sh --full

verify-digest:
	PYTHONPATH=src $(PYTHON) -c 'import json; from pathlib import Path; from sandbox_verify.artifact.release_digest import verify_source_tree_digest; exp=json.loads(Path("export-manifest.json").read_text())["aggregate_tree_sha256"]; ok,r=verify_source_tree_digest(".", exp); assert ok, r; print(exp)'

demo:
	PYTHONPATH=src $(PYTHON) -c 'from sandbox_verify.artifact.hardening_study import run_hardening_study; from sandbox_verify.verifier import benchmarks as B; from sandbox_verify.verifier.properties import check_p3_canonical_closure; c=B.case_glob_write_partial_pin(); r=check_p3_canonical_closure(c.policy, c.ir(), max_k=3, world=c.world); print("Z3 P3 witness:", r.status, "k=", r.witness.k, [s.operation for s in r.witness.steps if s.operation!="NOOP"]); s=run_hardening_study(); print("Hardening rows:", len(s.rows), {b: s.summary[b]["protected_blocking_rate_after"] for b in ("sbpl","bwrap","landlock")})'

test:
	PYTHONPATH=src $(PYTHON) -m pytest -q $(OFFLINE_TESTS)

test-full:
	PYTHONPATH=src $(PYTHON) -m pytest -q $(OFFLINE_TESTS) tests/test_auto_loop.py

figures:
	$(PYTHON) paper-scaffold/figures/src/gen_tab_oss.py
	$(PYTHON) paper-scaffold/figures/src/fig1_motivation.py
	$(PYTHON) paper-scaffold/figures/src/fig3_landlock.py
	$(PYTHON) paper-scaffold/figures/src/fig4_scalability.py

paper:
	$(MAKE) -C paper-scaffold pdf check-warnings
