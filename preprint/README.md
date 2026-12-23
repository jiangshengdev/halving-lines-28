# Building the preprint

The [seven-page preprint](halving-lines.pdf) presents the argument in English. The project **Halving Lines on 28 Points** makes version 1, dated 23 December 2026, publicly available with the [Lean 4 formalization](../lean/H28/Plane.lean). The [LaTeX source](halving-lines.tex) contains the exposition, tables and references. The [figure script](figure.py) reads the integer coordinates from [Certificate.lean](../lean/H28/Certificate.lean), checks the orbit construction and all pair counts, and draws one of the halving lines.

From the repository root, run

```bash
./preprint/build.sh --check
```

The script typesets in a temporary directory and compares the resulting PDF byte for byte. To rebuild the included PDF after editing the source, run `./preprint/build.sh` without the flag.

The reference build used Python 3.12, ReportLab 4.4.9 and pdfTeX 3.141592653-2.6-1.40.26 from TeX Live 2025/dev on Linux. It uses Latin Modern, Palatino-compatible math fonts, Helvetica-compatible text fonts, microtype, booktabs, titlesec, xcolor, fancyhdr, graphics and hyperref. A full TeX Live installation provides the LaTeX packages. Install ReportLab into the Python environment used by the script, for example with `python3 -m pip install reportlab==4.4.9` in a virtual environment.

Other TeX or font versions can change PDF bytes. Typesetting is separate from checking the Lean proof. The preprint has not undergone human peer review.
