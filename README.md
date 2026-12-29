<div align="center">

<h1>SandCert</h1>
<h3>Verifying and Hardening OS Sandbox Policy Compilers under Filesystem Mutation</h3>

<p>
  <strong>Shuxiao Xie</strong> &middot; Fudan University
</p>

<p>
  <a href="paper/SandCert.pdf"><img src="https://img.shields.io/badge/Paper-PDF%20(20p)-33416F?style=flat&logo=bookstack&logoColor=white" alt="Paper PDF"></a>
  <a href="paper-scaffold/README.md"><img src="https://img.shields.io/badge/LaTeX-Build%20Source-427781?style=flat&logo=latex&logoColor=white" alt="Build from Source"></a>
  <a href="#one-command-quickstart"><img src="https://img.shields.io/badge/Reproduce-reproduce.sh-3D7B69?style=flat&logo=gnubash&logoColor=white" alt="One-Command Reproduce"></a>
  <a href="#manual-setup-and-test-scope"><img src="https://img.shields.io/badge/Tests-1%2C035%2B%20Offline-7A6BA3?style=flat&logo=pytest&logoColor=white" alt="Offline Tests"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-536574?style=flat" alt="License: Apache-2.0"></a>
</p>

<p>
  <img src="paper-scaffold/figures/src/fig2_architecture.svg" alt="SandCert end-to-end verification, monotone hardening, and dual-kernel replay pipeline" width="94%">
</p>

<p><em>Starting from a single declarative workspace policy, SandCert synthesizes a compact test directory (Alg.&nbsp;2), runs four unmodified agent compilers across Seatbelt, Bubblewrap, and Landlock, checks compiled artifacts in Z3 up to four steps, applies 15 monotone hardening passes, and replays counterexamples on live macOS and Linux kernels.</em></p>

</div>

---

Companion artifact and instruction manual for the Fudan Graduate Program Analysis final paper (20 pages: 18 counted pages for body + Appendix A, plus 2 pages for Data Availability and References).

Sandbox compilers inspect a workspace directory snapshot at startup, while running commands can rename directories and create or modify files. SandCert unifies macOS Seatbelt, Linux Bubblewrap, and Linux Landlock over one mutable-POSIX operational semantics, proves a conditional four-step small-scope completeness bound via Myhill--Nerode quotient contraction, and automatically repairs compiled artifacts with 15 monotone hardening passes while quantifying Landlock's sibling write loss on absent files.

## One-command quickstart

From a fresh clone (macOS or Linux, Python 3.11+):

```sh
./reproduce.sh
```

`./reproduce.sh` (equivalent to `make reproduce`) automatically prepares a local `.venv` if `z3` or `pytest` is not already installed, then runs four self-contained checks with zero external checkouts or VMs required:

1. **Content-addressed digest verification** against [export-manifest.json](export-manifest.json).
2. **Live SandCert demo**: runs Myhill--Nerode quotient contraction (`depth 15 -> 2`), live Z3 bounded model checking synthesizing a 3-step `RENAME -> OPEN_WRITE -> RENAME` move-edit-restore counterexample, and the 75-row cross-backend monotone hardening study (`SBPL`, `bwrap`, `Landlock`).
3. **Offline regression suite**: executes all **1,035** self-contained verification, hardening, completeness, translation-validation, scalability, and export tests across 16 test modules (~60 s, 0 failures).
4. **Paper exhibits**: regenerates Figures 1, 3, 4 and Table 6 from the bundled data (when `matplotlib` is installed).

Optional flags:

```sh
./reproduce.sh --full    # also runs test_auto_loop.py (+44 Z3 end-to-end tests, 1,079 total, ~3 min)
./reproduce.sh --paper   # also compiles the 20-page PDF from paper-scaffold/ (requires TeX Live)
make help                # list all Makefile shortcuts (demo, test, test-full, figures, paper)
```

## Repository layout

| Path | Contents |
| --- | --- |
| [reproduce.sh](reproduce.sh) / [Makefile](Makefile) | One-command environment setup, live demo, tests, and exhibit reproduction |
| [src/sandbox_verify/](src/sandbox_verify/) | Unified semantics IR, Z3 BMC verifier, quotient contraction, 15 hardening passes, dual-kernel oracle, and exhibit builders |
| [tests/](tests/) | 21 released regression test suites (1,220 tests total; 1,079 fully offline) |
| [docs/](docs/) | Core calculus, formal semantics, backend semantics, audit catalog, and OpenShell prover analysis |
| [tools/upstream-drivers/](tools/upstream-drivers/) | Rust dump-driver sources for pinned `codex` and `openshell` |
| [paper/SandCert.pdf](paper/SandCert.pdf) | Compiled 20-page paper PDF |
| [paper-scaffold/](paper-scaffold/) | Standalone LaTeX sources, 38-entry bibliography, Palette A figure scripts, and bundled summary data |

## Manual setup and test scope

Tested environment: Python 3.13.14, `z3-solver` 5.5.0, `pytest` 9.2.0, `matplotlib`, and TeX Live `acmart`.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install 'z3-solver>=4.12' 'pytest>=8' matplotlib
```

- **Self-contained offline suite (1,079 tests across 17 modules, no upstream checkouts or VM required)**: run `make test` (1,035 fast tests) or `make test-full` (adds `tests/test_auto_loop.py`, 1,079 tests total).
- **Upstream compiler and live-kernel suites (5 modules)**: `tests/test_extractors.py`, `tests/test_oracle_live_harness.py`, `tests/test_real_upstream_compilers.py`, `tests/test_auto_loop_real_compilers.py`, and `tests/test_oss_eval.py` invoke pinned upstream Node.js/Rust compilers and host macOS `sandbox-exec` / Linux `bwrap`+Landlock kernels. To run them, check out the pinned commits listed below under a directory and export `SANDBOX_VERIFY_TARGETS_ROOT=/path/to/targets` with the Rust drivers compiled under `tools/upstream-drivers/`.

## Reproduce figures, Table 6, and PDF

All four exhibit scripts run standalone against bundled data under `paper-scaffold/data/`:

```sh
python3 paper-scaffold/figures/src/fig1_motivation.py
python3 paper-scaffold/figures/src/fig3_landlock.py
python3 paper-scaffold/figures/src/fig4_scalability.py
python3 paper-scaffold/figures/src/gen_tab_oss.py
```

Figure 2 ships as editable SVG (`paper-scaffold/figures/src/fig2_architecture.svg`) and PDF. To rebuild the 20-page PDF from source (requires Make, TeX Live with `acmart`, `pdflatex`, and `bibtex`):

```sh
cd paper-scaffold && make pdf && make check-warnings
```

See [paper-scaffold/README.md](paper-scaffold/README.md) for warning gates and cleanup targets.

## Pinned upstream inputs

[targets-manifest.json](targets-manifest.json) records the four unmodified upstream compiler commits, and [oss-corpus-manifest.json](oss-corpus-manifest.json) pins the 30 open-source repositories evaluated in Section 6.3.

| Compiler | Pinned Commit |
| --- | --- |
| sandbox-runtime | `49abe53d05cc28c6de5cf9d556aa397598608ffd` |
| codex | `ad29dc197acc3e38c27f01969b6826214825e188` |
| gemini-cli | `84cf74b131c2fce9c57d6f7aa7fff2602149b146` |
| openshell | `cc422a58be8d32c3909c9ac1679cb73506bd102e` |

## Verify the export digest

The content-addressed SHA-256 in [export-manifest.json](export-manifest.json) binds the allowlisted source code, tests, docs, `pyproject.toml`, and manifests (excluding `README.md`, `LICENSE`, `reproduce.sh`, `Makefile`, `tools/upstream-drivers/`, `paper/`, and `paper-scaffold/`):

```sh
make verify-digest
```

## Responsible disclosure

Standalone live exploit payloads (`oracle/pocs/`), the end-to-end discovery suite (`test_e2e_discovery.py`), and detailed vendor finding notes (`findings-deep-audit.md`) are withheld under coordinated responsible disclosure. Please report security issues directly through each upstream maintainer's private security channel.
