# =====================================================================
#  paper-scaffold/Makefile
# ---------------------------------------------------------------------
#  Every path in this file is relative.  An absolute host path here would
#  leak into the anonymous artifact export, so `make check-warnings`
#  fails the build if one appears anywhere under paper-scaffold/.
#
#  Targets
#    pdf             full 4-pass build (pdflatex, bibtex, pdflatex x2)
#    sync-exhibits   refresh data/ from the run artifacts under ../runs/
#                    (override the location with RUNS=<path>)
#    check-warnings  fail on any LaTeX error, undefined reference or
#                    citation, BibTeX warning, overfull box over
#                    $(HBOX_TOL)pt, absolute host path, or a hand-authored
#                    .tex whose basename collides with a generated one
#    clean           remove every build artifact, leaving sources only
#    distclean       clean, plus anything a stray editor left behind
# =====================================================================

TEX        := pdflatex
TEXFLAGS   := -interaction=nonstopmode -halt-on-error -file-line-error
BIB        := bibtex
MAIN       := main
RUNS       := ../runs

# Overfull boxes at or below this many points are cosmetic and ignored.
HBOX_TOL   := 5

# ---------------------------------------------------------------------
#  BibTeX warnings that are expected and must NOT be "fixed".
#
#  ACM-Reference-Format warns when a recommended field is absent. Each
#  of the six below is absent because the project's primary-source
#  ledger records it as absent: the fetched record carries no publisher
#  address for those four proceedings, and the two OpenShell entries
#  carry no author at all (the pinned commit is their identifier). The
#  ledger's rule is that fields are transcribed, never inferred, so
#  filling these in would mean inventing metadata to silence a style
#  recommendation. They are recorded here instead, exactly, so that the
#  gate still fails the moment any NEW BibTeX warning appears.
# ---------------------------------------------------------------------
define BIB_EXPECTED
Warning--empty address in zelkova-fmcad-2018
Warning--empty address in sandscout-ccs-2016
Warning--empty address in landlock-isdfs-2026
Warning--empty address in symcert-fmcad-2026
Warning--empty author in openshell-2026
Warning--empty author in openshell-docs-2026
endef
export BIB_EXPECTED

# Build artifacts are excluded from the source hygiene scan; the TeX log
# legitimately records the local TeX Live tree, which is not a source path.
SRCEXCL    := --exclude-dir=.git --exclude=*.log --exclude=*.aux \
              --exclude=*.blg --exclude=*.bbl --exclude=*.out \
              --exclude=*.pdf --exclude=*.toc --exclude=*.fls

# Exhibit sources, all relative.  Keep in step with the comments at the
# head of macros-bridge.tex and figures/fig-scalability.tex.
EXHIBITS   := $(RUNS)/d7fdff91abc642a5a1097b280fde4c66/paper-exhibits
SCALE      := $(RUNS)/rq4-scale-full
CORPUS     := $(RUNS)/corpus-200-full
AUTOLOOP   := $(RUNS)/stage3-auto-loop/real-4-agents
OSSCORPUS  := $(RUNS)/stage3-oss-corpus

.PHONY: all pdf bib clean distclean check-warnings sync-exhibits help

all: pdf

# ---------------------------------------------------------------------
#  Build.  The specified sequence is pdflatex -> bibtex -> pdflatex ->
#  pdflatex, and that sequence already reaches the fixed point: the .aux
#  after the third pdflatex is identical to the .aux after the fourth.
#  It does not reach a clean *log*, though.  Floats only settle once the
#  bibliography exists, so the third pass moves a section onto the next
#  page and then correctly reports "Label(s) may have changed". A fourth
#  pdflatex changes nothing and clears that warning, which is the
#  difference between a clean build and a build that merely compiles.
# ---------------------------------------------------------------------
pdf:
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(BIB) $(MAIN)
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(TEX) $(TEXFLAGS) $(MAIN).tex
	$(TEX) $(TEXFLAGS) $(MAIN).tex

bib:
	$(BIB) $(MAIN)

# ---------------------------------------------------------------------
#  Refresh data/ from the run artifacts.  The copies are byte-identical
#  by design: captions are rewritten on import by \InputExhibit, never in
#  the generated file, so a refresh never has to be re-edited.
# ---------------------------------------------------------------------
sync-exhibits:
	@for d in "$(EXHIBITS)" "$(SCALE)" "$(CORPUS)" "$(AUTOLOOP)" "$(OSSCORPUS)"; do \
	  test -d "$$d" || { \
	    echo "sync-exhibits: no artifact tree at $$d"; \
	    echo "  The run artifacts are expected at <repo>/runs/. A pruned"; \
	    echo "  checkout will not have them; point the target at a tree that"; \
	    echo "  does with:  make sync-exhibits RUNS=<path to runs>"; \
	    echo "  data/ is already a faithful copy, so nothing is stale."; \
	    exit 1; }; \
	done
	cp -f $(EXHIBITS)/paper-macros.tex            data/
	cp -f $(EXHIBITS)/tab-e2e-verification.tex    data/
	cp -f $(EXHIBITS)/tab-hardening-usability.tex data/
	cp -f $(EXHIBITS)/tab-live-oracle.tex         data/
	cp -f $(EXHIBITS)/tab-scalability.tex         data/
	cp -f $(EXHIBITS)/fig-scale-s1.csv            data/
	cp -f $(EXHIBITS)/fig-scale-s2.csv            data/
	cp -f $(EXHIBITS)/fig-scale-s3.csv            data/
	cp -f $(SCALE)/scale-s1-k.csv                 data/
	cp -f $(SCALE)/scale-s2-rules.csv             data/
	cp -f $(SCALE)/scale-s3-contraction.csv       data/
	cp -f $(SCALE)/scale-s4-summary.csv           data/
	cp -f $(SCALE)/scale-tables.tex               data/
	cp -f $(CORPUS)/corpus-tables.tex             data/
	cp -f $(CORPUS)/corpus-stress-rules.csv       data/
	cp -f $(CORPUS)/corpus-eligibility.csv        data/
	cp -f $(AUTOLOOP)/auto-loop-tables.tex        data/
	cp -f $(OSSCORPUS)/oss-tables.tex             data/
	@chmod u+w data/*
	@echo "data/ refreshed from $(RUNS)"

# ---------------------------------------------------------------------
#  Build hygiene gate.  Reads main.log and main.blg and fails loudly.
#  Checked in order: anonymity first, because an anonymity defect is the
#  only one that cannot be fixed after submission.
# ---------------------------------------------------------------------
check-warnings:
	@fail=0; \
	echo "== anonymity: absolute host paths in sources =="; \
	if grep -rIn $(SRCEXCL) -e '/[U]sers/' -e '/[h]ome/' \
	     -e '/[v]ar/folders/' . >/dev/null 2>&1; then \
	  echo "  FAIL: absolute host path under paper-scaffold/"; \
	  grep -rIn $(SRCEXCL) -e '/[U]sers/' -e '/[h]ome/' \
	     -e '/[v]ar/folders/' . | head -20; fail=1; \
	else echo "  ok"; fi; \
	echo "== generated/authored basename collisions =="; \
	dup=""; \
	for g in data/*.tex; do \
	  b=$${g##*/}; \
	  for a in *.tex sections/*.tex figures/*.tex tables/*.tex; do \
	    test "$${a##*/}" = "$$b" && dup="$$dup $$a"; \
	  done; \
	done; \
	if test -n "$$dup"; then \
	  echo "  FAIL: a hand-authored .tex shares a basename with a generated one."; \
	  echo "  The ledger's single-source gate excludes data/ BY FILE NAME, so the"; \
	  echo "  collision silently drops the authored file out of the enforced scan."; \
	  echo "  Rename the authored file; exhibit wrappers use wrap-<exhibit>.tex."; \
	  for a in $$dup; do echo "    $$a"; done; fail=1; \
	else echo "  ok (no authored file is shadowed by a generated one)"; fi; \
	test -f $(MAIN).log || { echo "no $(MAIN).log -- run 'make pdf' first"; exit 1; }; \
	echo "== LaTeX errors =="; \
	if grep -E '^(! |[^ ]+\.(tex|cls|sty|bib|def|cfg):[0-9]+: )' $(MAIN).log >/dev/null 2>&1; then \
	  echo "  FAIL:"; grep -E '^(! |[^ ]+\.(tex|cls|sty|bib|def|cfg):[0-9]+: )' $(MAIN).log | head -20; fail=1; \
	else echo "  ok"; fi; \
	echo "== undefined references and citations =="; \
	if grep -E 'Reference .* undefined|Citation .* undefined|There were undefined references' \
	     $(MAIN).log >/dev/null 2>&1; then \
	  echo "  FAIL:"; grep -E 'Reference .* undefined|Citation .* undefined' \
	     $(MAIN).log | head -20; fail=1; \
	else echo "  ok"; fi; \
	echo "== multiply-defined labels =="; \
	if grep -E 'multiply.defined|There were multiply-defined labels' \
	     $(MAIN).log >/dev/null 2>&1; then \
	  echo "  FAIL:"; grep -E 'multiply.defined' $(MAIN).log | head -20; fail=1; \
	else echo "  ok"; fi; \
	echo "== LaTeX, class and package warnings =="; \
	if grep -E 'LaTeX Warning|LaTeX Font Warning|Class .* Warning|Package .* Warning' \
	     $(MAIN).log >/dev/null 2>&1; then \
	  echo "  FAIL:"; grep -E 'LaTeX Warning|LaTeX Font Warning|Class .* Warning|Package .* Warning' \
	     $(MAIN).log | head -20; fail=1; \
	else echo "  ok"; fi; \
	echo "== BibTeX errors =="; \
	if test -f $(MAIN).blg; then \
	  if grep -E "I was expecting|---line [0-9]+ of file|^Illegal|^Sorry|error message" \
	       $(MAIN).blg >/dev/null 2>&1; then \
	    echo "  FAIL:"; grep -E "I was expecting|---line [0-9]+ of file|^Illegal|^Sorry|error message" \
	       $(MAIN).blg | head -20; fail=1; \
	  else echo "  ok (`grep -c '^Database file' $(MAIN).blg | tr -d ' '` database, 0 errors)"; fi; \
	  echo "== BibTeX warnings beyond the recorded set =="; \
	  if grep '^Warning--' $(MAIN).blg | grep -vxF "$$BIB_EXPECTED" >/dev/null 2>&1; then \
	    echo "  FAIL: unrecorded BibTeX warning"; \
	    grep '^Warning--' $(MAIN).blg | grep -vxF "$$BIB_EXPECTED" | head -20; fail=1; \
	  else echo "  ok (only the `grep -c '^Warning--' $(MAIN).blg | tr -d ' '` recorded entries)"; fi; \
	else echo "  no $(MAIN).blg"; fail=1; fi; \
	echo "== overfull boxes over $(HBOX_TOL)pt =="; \
	big=`grep -oE 'Overfull \\\\[hv]box \\([0-9.]+pt too' $(MAIN).log \
	     | grep -oE '[0-9.]+pt' | sed 's/pt$$//' \
	     | awk -v tol=$(HBOX_TOL) '$$1+0 > tol' | wc -l | tr -d ' '`; \
	if test "$$big" != "0"; then \
	  echo "  FAIL: $$big box(es) over $(HBOX_TOL)pt"; \
	  grep -E 'Overfull \\\\[hv]box' $(MAIN).log | head -20; fail=1; \
	else echo "  ok (`grep -c 'Overfull .\\?.box' $(MAIN).log | tr -d ' '` total, all <= $(HBOX_TOL)pt)"; fi; \
	echo; \
	if test $$fail -eq 0; then echo "BUILD CLEAN"; else echo "BUILD NOT CLEAN"; exit 1; fi

# ---------------------------------------------------------------------
#  Leave only sources behind.  Run before committing: a stray .aux or
#  .bbl in the working tree pollutes `git status` and the review diff.
# ---------------------------------------------------------------------
clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out \
	      $(MAIN).pdf $(MAIN).toc $(MAIN).lof $(MAIN).lot $(MAIN).fls \
	      $(MAIN).fdb_latexmk $(MAIN).synctex.gz $(MAIN).run.xml \
	      $(MAIN).bcf $(MAIN).nav $(MAIN).snm $(MAIN).vrb $(MAIN).spl
	rm -f sections/*.aux figures/*.aux tables/*.aux
	rm -f *.auxlock
	@echo "clean"

distclean: clean
	rm -f *~ sections/*~ figures/*~ tables/*~ data/*~

help:
	@echo "targets: pdf | sync-exhibits | check-warnings | clean | distclean"
