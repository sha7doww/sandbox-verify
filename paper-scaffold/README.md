# Build SandCert from source

Run these commands in this directory. The supplied figures, tables,
bibliography and rendered macros are enough to typeset all 20 pages.
Install Make, TeX Live with `acmart`, pdfLaTeX and BibTeX, and Poppler for
`pdfinfo`.

```sh
make pdf && make check-warnings
pdfinfo main.pdf | grep Pages
```

Expect `BUILD CLEAN` and 20 pages, including two pages for Data Availability
and References. The check rejects unresolved citations, unexpected warnings
and overfull boxes larger than 5 pt. Six known BibTeX warnings are allowed.
Save `main.pdf` before running `make clean`, which removes it and temporary files.

## Regenerate the exhibits

With Python 3.11+ and Matplotlib installed, run the following before building.

```sh
python3 figures/src/fig1_motivation.py
python3 figures/src/fig3_landlock.py
python3 figures/src/fig4_scalability.py
python3 figures/src/gen_tab_oss.py
```

Figure 1 is drawn in Python. Figure 2 ships as a PDF with the editable SVG
in `figures/src/`. Figure 3 and Table 6 use `data/oss-eval-summary.json`.
Figure 4 reads the scale CSVs. Set `SANDCERT_PREVIEW=1` to also render PNG previews.

The build uses `data/evidence-macros.tex` and the summary when the original
ledger and run report are absent. The optional `sync-exhibits` Make target
requires private run data and is unnecessary for this build.
