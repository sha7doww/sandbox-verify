#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

RUN_FULL=0
RUN_PAPER=0
for arg in "$@"; do
  case "$arg" in
    --full)  RUN_FULL=1 ;;
    --paper) RUN_PAPER=1 ;;
    -h|--help)
      echo "Usage: ./reproduce.sh [--full] [--paper]"
      echo "  (default)  verify digest, run live SandCert demo, run 1,035 offline tests, regenerate figures/Table 6"
      echo "  --full     also run tests/test_auto_loop.py (+44 Z3 tests, 1,079 offline tests total)"
      echo "  --paper    also rebuild paper-scaffold/main.pdf via Make + TeX Live"
      exit 0 ;;
    *) echo "Unknown option: $arg" >&2; exit 2 ;;
  esac
done

pick_python() {
  if [ -n "${PYTHON:-}" ] && "$PYTHON" -c "import z3, pytest" >/dev/null 2>&1; then
    echo "$PYTHON"; return 0
  fi
  if [ -x "$ROOT/.venv/bin/python" ] && "$ROOT/.venv/bin/python" -c "import z3, pytest" >/dev/null 2>&1; then
    echo "$ROOT/.venv/bin/python"; return 0
  fi
  if command -v python3 >/dev/null 2>&1 && python3 -c "import z3, pytest" >/dev/null 2>&1; then
    command -v python3; return 0
  fi
  echo "[setup] Creating .venv and installing z3-solver, pytest, matplotlib..." >&2
  python3 -m venv "$ROOT/.venv"
  "$ROOT/.venv/bin/python" -m pip install --upgrade pip >/dev/null
  "$ROOT/.venv/bin/python" -m pip install 'z3-solver>=4.12' 'pytest>=8' matplotlib
  echo "$ROOT/.venv/bin/python"
}

PY="$(pick_python)"
echo "== Using Python: $PY ($("$PY" -c 'import sys, z3; print(f"Python {sys.version.split()[0]}, Z3 {z3.get_version_string()}")')) =="

echo
echo "== [1/4] Verifying content-addressed export digest =="
PYTHONPATH="$ROOT/src" "$PY" - <<'PY'
import json
from pathlib import Path
from sandbox_verify.artifact.release_digest import verify_source_tree_digest

expected = json.loads(Path("export-manifest.json").read_text(encoding="utf-8"))["aggregate_tree_sha256"]
ok, reason = verify_source_tree_digest(".", expected)
if not ok:
    raise SystemExit(f"Digest verification failed: {reason}")
print(f"OK  aggregate_tree_sha256 = {expected}")
PY

echo
echo "== [2/4] Running live SandCert demo (quotient contraction + Z3 BMC + 75-row hardening study) =="
PYTHONPATH="$ROOT/src" "$PY" - <<'PY'
from sandbox_verify.artifact.hardening_study import run_hardening_study
from sandbox_verify.completeness.residuals import Glob, ResidualAutomaton, Subpath
from sandbox_verify.verifier import benchmarks as B
from sandbox_verify.verifier.properties import check_p3_canonical_closure

ra = ResidualAutomaton([Subpath("/ws"), Glob("/ws/**/.env")])
deep = "/ws/a/b/c/d/e/f/g/h/i/j/k/l/m/n/.env"
short = "/" + "/".join(ra.contract_path(deep))
print(f"[Quotient] D_sel={ra.d_sel}, states={ra.state_count}: depth-15 '{deep}' -> '{short}'")

case = B.case_glob_write_partial_pin()
res_k2 = check_p3_canonical_closure(case.policy, case.ir(), max_k=2, world=case.world)
res_k3 = check_p3_canonical_closure(case.policy, case.ir(), max_k=3, world=case.world)
ops = [s.operation for s in res_k3.witness.steps if s.operation != "NOOP"]
print(f"[Z3 BMC]   partial-pin P3: k<=2 -> {res_k2.status.upper()}, "
      f"k<=3 -> {res_k3.status.upper()} (k={res_k3.witness.k}, trace={' -> '.join(ops)}, {res_k3.solve_time_ms:.1f} ms)")

study = run_hardening_study()
print(f"[Harden]   {len(study.rows)} policy-backend rows (25 policies x 3 backends):")
for backend in ("sbpl", "bwrap", "landlock"):
    s = study.summary[backend]
    sh = s["benign_by_scenario"]["shared_ancestor"]
    print(f"  {backend:8s}: protected blocked {s['protected_blocking_rate_before']:.1%} -> "
          f"{s['protected_blocking_rate_after']:.1%}, shared-ancestor benign lost {sh['lost']}/{sh['eligible']}, "
          f"idempotent={s['idempotence_rate']:.0%}")
PY

echo
echo "== [3/4] Running self-contained offline regression test suite =="
OFFLINE_TESTS=(
  tests/test_adversarial_audit.py
  tests/test_artifact.py
  tests/test_ast_ir_translation_validation.py
  tests/test_aud05_evidence_channel.py
  tests/test_completeness_lemmas.py
  tests/test_corpus_scale.py
  tests/test_eval.py
  tests/test_exhibits.py
  tests/test_harden.py
  tests/test_ir_landlock_parity.py
  tests/test_oracle.py
  tests/test_release_binding.py
  tests/test_scale_eval.py
  tests/test_smt_verify.py
  tests/test_stage2_adversarial_audit.py
  tests/test_verifier.py
)
if [ "$RUN_FULL" -eq 1 ]; then
  OFFLINE_TESTS+=(tests/test_auto_loop.py)
fi
PYTHONPATH="$ROOT/src" "$PY" -m pytest -q "${OFFLINE_TESTS[@]}"

echo
echo "== [4/4] Regenerating Table 6 and Figures 1, 3, 4 =="
"$PY" paper-scaffold/figures/src/gen_tab_oss.py
if "$PY" -c "import matplotlib" >/dev/null 2>&1; then
  "$PY" paper-scaffold/figures/src/fig1_motivation.py
  "$PY" paper-scaffold/figures/src/fig3_landlock.py
  "$PY" paper-scaffold/figures/src/fig4_scalability.py
else
  echo "[skip] matplotlib not installed in $PY; skipping PDF figure redraw (prebuilt PDFs are in paper-scaffold/figures/)."
fi

if [ "$RUN_PAPER" -eq 1 ]; then
  echo
  echo "== [Paper] Building 20-page PDF from paper-scaffold/ =="
  (cd paper-scaffold && make pdf && make check-warnings)
fi

echo
echo "ALL CHECKS PASSED. Paper PDF: paper/SandCert.pdf"
