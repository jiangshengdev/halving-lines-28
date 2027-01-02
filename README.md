# The maximum number of halving lines on 28 points

[![H28 clean build and kernel replay](https://github.com/jiangshengdev/halving-lines-28/actions/workflows/verify-h28.yml/badge.svg?branch=main)](https://github.com/jiangshengdev/halving-lines-28/actions/workflows/verify-h28.yml) · Latest run on `main` (may predate HEAD)

**[Version 3 manuscript](preprint/halving-lines.pdf) · 1 January 2027** · [TeX and version history](preprint/README.md)

This repository revision updates publication information and preserves the mathematics and [proof snapshot](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05). The preferred citation identifies the [published Hexagon v3](https://hexagonmath.org/2612.09142v3).

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-28/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

Lean 4.37.0 · Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`

**h(28) = 63.** Given 28 points in the real plane with no three collinear, at most 63 distinct lines have 13 points in each open half-plane. The [integer configuration](lean/H28/Certificate.lean) attains this bound.

[Hexagon v3](https://hexagonmath.org/2612.09142v3) · [Official PDF](https://hexagonmath.org/pdf/2612.09142v3) · [Official source](https://hexagonmath.org/src/2612.09142v3) · [Earlier Hexagon v2](https://hexagonmath.org/2612.09142v2) · [Earlier Hexagon v1](https://hexagonmath.org/2612.09142v1)

Hexagon published [Jiang Sheng](https://orcid.org/0009-0006-4414-2264)’s preprint as version 3 on 1 January 2027. The stamped v2 PDF retains the original project byline. Version 3 credits Jiang Sheng by name.

[AMS template and earlier edition](preprint/README.md) · [Inspect the exact theorem](lean/H28/Plane.lean) · [Review the kernel audit](audit/README.md)

This **AI-generated research preprint** and its Lean 4 formalization are publicly available. OpenAI Codex developed most of the proof and formalization under Jiang Sheng’s direction. The human submitter has not independently verified the full proof. Claude and Gemini independently reviewed the computational proof. The preprint has not undergone human peer review. See [contributions, citation and reuse](CONTRIBUTIONS.md) for the scope of these checks and the project’s attribution policy.

## What Lean proves

[`H28.halving_lines_28`](lean/H28/Plane.lean) states the result using real arithmetic and finite sets. It counts distinct zero sets of all real affine equations with a nonzero normal vector. Equal lines count once. The conclusion `IsGreatest … 63` combines attainment with a universal upper bound.

The sweep turns a halving line into an adjacent exchange at the middle of a permutation. The stronger [word bound](lean/H28/Result.lean) applies even to reversals with no geometric realization. Deleting three labels and counting exchanges leaves two possible triples of group sizes. The [finite proof](lean/H28/Finite/Terminal.lean) excludes both.

The two certificate checks share the sweep, deletion argument, bounds on group sizes and coverage lemmas for each group. They differ in how they represent the arcs and test the final products.

| To examine | Start here |
| --- | --- |
| Parallel ties and the sweep | [Projection](lean/H28/Projection.lean) and [Geometry](lean/H28/Geometry.lean) |
| The three arcs and their gate counts | [Trim](lean/H28/Trim.lean) and [Deep](lean/H28/Deep.lean) |
| Why only `(7, 9, 9)` and `(8, 8, 9)` survive | [Ordinal](lean/H28/Ordinal.lean) and [Lengths](lean/H28/Lengths.lean) |
| Why the certificates cover every required path | [Profiles](lean/H28/Profiles.lean), [Dense](lean/H28/Finite/Dense.lean) and [Sparse](lean/H28/Finite/Sparse.lean) |
| A second route using normalized arcs | [Second](lean/H28/Second.lean) and [Join](lean/H28/Join/Bridge.lean) |

## Reproduce the check

Use Linux with Bash, Git, GNU coreutils, Python 3.10 or newer and [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) including Lake. With [elan](https://github.com/leanprover/elan) installed, `elan toolchain install leanprover/lean4:v4.37.0` supplies the toolchain. Run from the repository root with network access to GitHub for the nine pinned dependencies and to the Mathlib cache for their build artifacts. A 16 GiB Linux machine is suitable. Allow time for a full source build.

```bash
./verify.sh
```

The [regular GitHub Actions workflow](.github/workflows/verify-h28.yml) checks the triggering revision on pushes to main and the upgrade branch, pull requests to main and manual runs. It verifies the Linux toolchain archive by SHA-256 and also runs certificate regeneration. It uses no GitHub Actions build cache. The verifier requests the pinned Mathlib dependency artifacts with `lake exe cache get`. It unsets `CI` internally because Mathlib’s `says` tactic checks for the presence of that variable. This keeps local and hosted checks in the same elaboration environment.

The script first checks [SHA256SUMS](SHA256SUMS). It then fetches the [locked dependencies](lean/lake-manifest.json), builds from source in a fresh temporary directory, checks theorem statements and axioms, and replays the proof dependencies in an empty Lean environment. The replay runs in a separate process using the same Lean kernel implementation. The script compares the results with the checked-in receipts and removes its temporary files. A successful run ends with

```text
Kernel replay from an empty environment, 15479 declarations
verified H28.halving_lines_28  axioms #[propext, Classical.choice, Quot.sound]
PASS  Clean build, theorem statements, axioms, proof routes and replay all match.
```

### Optional checks

| Command from the repository root | Expected result |
| --- | --- |
| `sha256sum --check --quiet SHA256SUMS` | Exit code zero and no output for an intact snapshot |
| `python3 -I -B -S lean/tools/check_regeneration.py` | All 113 generated proof and certificate files agree byte for byte |
| `./preprint/build.sh --check` | The rebuilt PDF is identical in the [documented typesetting environment](preprint/README.md) |

For an optional comparison, [Challenge](lean/Challenge.lean) states the theorem with a deliberate hole confined to the comparison target. [Solution](lean/Solution.lean) applies the full proof at the same type. On Linux with bubblewrap, run `cd lean && lake comparator --config comparator.json` from a fresh checkout.

For export checks, run [the comparison script](lean/tools/compare-exports.sh) from a trusted checkout. It uses Comparator’s sandbox, checks Solution with con-ron and NanoDa, and tests a changed bound, a missing proof and a cleared table. To limit decimal conversion costs, the elaborator represents each of the 100 unchanged binary tables as a sum of shifted numerals of at most 512 bytes each.

The [Palomar preflight](https://github.com/jiangshengdev/halving-lines-28/actions/runs/52189005384) checked the [frozen proof snapshot](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05) separately from the regular workflow.

The [verification notes](audit/README.md) explain the trust boundary, all 201 theorem roots and the 75,136 finite cases.

## Citation and reuse

The [original Lean 4.19.0 source](https://github.com/jiangshengdev/halving-lines-28/tree/4fa7f19ef01f54652182fbde4fc8e8e482bf5dfb) was [verified](https://github.com/jiangshengdev/halving-lines-28/actions/runs/52104246458) before the Lean 4.37.0 port on a [revision adding only the CI workflow](https://github.com/jiangshengdev/halving-lines-28/commit/2018fe60726fe1eb0676f0513822b23e86495f3d).

The [preferred citation](CITATION.cff) credits **Jiang Sheng** for the [Hexagon v3 paper](https://hexagonmath.org/2612.09142v3), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the proof separately under **Halving Lines on 28 Points** and include the exact Git commit you used. The [citation guide](CONTRIBUTIONS.md#how-to-cite-this-result) distinguishes the historical software release from the current Lean 4.37.0 proof. The [MIT License](LICENSE) covers the formalization code and certificates in this branch as detailed in [Reuse](CONTRIBUTIONS.md#reuse).
