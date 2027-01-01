# The maximum number of halving lines on 28 points

**Version 3 · 1 January 2027** · [Jiang Sheng](https://orcid.org/0009-0006-4414-2264) (family name Jiang, given name Sheng)

[Author-compiled PDF, 7 pages](halving-lines.pdf) · [Source](halving-lines.tex) · [AMS template](amsart-template.tex) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Hexagon 2612.09142v3](https://hexagonmath.org/2612.09142v3) · [Stamped PDF](https://hexagonmath.org/pdf/2612.09142v3) · [Published source](https://hexagonmath.org/src/2612.09142v3)

Hexagon published version 3 on 1 January 2027. The PDF in this directory is the author compilation without the platform stamp. The paper has not undergone human peer review. The mathematical results and [MIT-licensed proof snapshot](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05) are unchanged. The first two PDFs used the historical project byline **Halving Lines on 28 Points**. This revision uses the personal byline on the Hexagon record, adds the subject classification and keywords, and identifies the exact proof software. The historical software credit is unchanged.

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-28/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

## Previous version 2

[Hexagon 2612.09142v2](https://hexagonmath.org/2612.09142v2) · [Stamped PDF](https://hexagonmath.org/pdf/2612.09142v2) · [Submitted source](https://hexagonmath.org/src/2612.09142v2) · [Archived Git edition](https://github.com/jiangshengdev/halving-lines-28/tree/40cb46900336bcd1b67393304c9093ecc60bee3a/preprint)

Hexagon published v2 on 29 December 2026. The archive preserves the earlier author compilation without the platform stamp. Cite version 3 and the exact proof revision separately.

The [earlier v1 repository edition](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05/preprint) preserves the original [PDF](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/preprint/halving-lines.pdf), [TeX source](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/preprint/halving-lines.tex), figure script and build instructions. The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [contributions and reuse](../CONTRIBUTIONS.md) for attribution, review scope and the separate license for the proof. The preprint has not undergone human peer review.

## Build and compare

Run from the repository root with Python, ReportLab and pdfLaTeX installed.

```bash
./preprint/build.sh --check
```

The [figure script](figure.py) reads the integer coordinates from [Certificate.lean](../lean/H28/Certificate.lean), checks the orbit, all 3,276 triples and all 378 pairs, then draws a halving line in grayscale. The build script typesets in a temporary directory and compares the output byte for byte with the checked-in PDF. To regenerate the repository PDF after editing its source, run `./preprint/build.sh` without the flag. These commands do not run the Lean verification. The [checksum manifest](../SHA256SUMS) covers the source files and PDF.

The reference build used Python 3.12, ReportLab 4.4.9 and pdfTeX 3.141592653-2.6-1.40.26 from TeX Live 2025/dev on Linux. Install ReportLab with `python3 -m pip install reportlab==4.4.9` in the Python environment used by the script. A full TeX Live installation supplies the required packages. Other TeX, library or font versions can change the PDF bytes.

## Current A4 edition checksums

| File | SHA-256 |
| --- | --- |
| [halving-lines.tex](halving-lines.tex) | `29104fb7c3dddbde344590d2885452a2c225c524d589e48b6e05b259722915f1` |
| [halving-lines.pdf](halving-lines.pdf) | `9e89d72d5e8cc85f596e1823885369e6ad9f4d460ac86c2fe6fe16c5ffdd2fe4` |
| [amsart-template.tex](amsart-template.tex) | `01e9e66f1938ee0d15c14d812e924a06d637930ae2eb2ca3241618faeb207f98` |

## Reuse the layout

Copy [amsart-template.tex](amsart-template.tex) into a new working directory. Set both the PDF metadata and the visible title, byline and date. Preserve the paper's own disclosures, acknowledgments, references and license. Put paper-specific mathematical macros in the preamble and the manuscript after the title block. The [complete article](halving-lines.tex) shows the layout in use and compiles independently of the template file.

- Use `amsart` at 11 pt in one column with `\usepackage[a4paper,margin=1in]{geometry}`. The text area is 159.2 × 246.2 mm.
- Keep the standard AMS paragraph and display spacing. Use Latin Modern, black text, grayscale figures and unshaded tables.
- Set `\pagestyle{plain}` in the preamble and `\thispagestyle{plain}` after `\maketitle` for a title-page byline and centered page numbers without running heads.
- Place `\setlength{\footskip}{24pt}` immediately after loading `geometry`. This moves the page numbers down by about 4.2 mm from the AMS default while preserving the text area and page breaks.
