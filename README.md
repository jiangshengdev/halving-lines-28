# The maximum number of halving lines on 28 points

**Halving Lines on 28 Points** · Version 1 · 23 December 2026

**h(28) = 63.** Given 28 points in the real plane with no three collinear, at most 63 distinct lines have 13 points in each open half-plane. The [integer configuration](lean/H28/Certificate.lean) attains this bound.

[Read the preprint](preprint/halving-lines.pdf) · [View its source](preprint/halving-lines.tex) · [Inspect the exact theorem](lean/H28/Plane.lean) · [Review the kernel audit](audit/README.md)

This **AI-assisted research preprint** and its Lean 4 formalization are publicly available. OpenAI Codex helped develop the proof and formalization. Claude and Gemini independently reviewed the computational proof. The preprint has not undergone human peer review. See [contributions, citation and reuse](CONTRIBUTIONS.md) for the scope of these checks and the project’s attribution policy.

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

Use Linux with Bash, Git, GNU coreutils, Python 3.10 or newer and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) including Lake. With [elan](https://github.com/leanprover/elan) installed, `elan toolchain install leanprover/lean4:v4.19.0` supplies the toolchain. Run from the repository root with network access to GitHub for the nine pinned dependencies. A 16 GiB Linux machine is suitable. Allow time for a full source build.

```bash
./verify.sh
```

The script first checks [SHA256SUMS](SHA256SUMS). It then fetches the [locked dependencies](lean/lake-manifest.json), builds from source in a fresh temporary directory, checks theorem statements and axioms, and replays the proof dependencies in an empty Lean environment. The replay runs in a separate process using the same Lean kernel implementation. The script compares the results with the checked-in receipts and removes its temporary files. A successful run ends with

```text
Kernel replay from an empty environment, 12549 declarations
verified H28.halving_lines_28  axioms #[propext, Quot.sound, Classical.choice]
PASS  Clean build, theorem statements, axioms, proof routes and replay all match.
```

### Optional checks

| Command from the repository root | Expected result |
| --- | --- |
| `sha256sum --check --quiet SHA256SUMS` | Exit code zero and no output for an intact snapshot |
| `python3 -I -B -S lean/tools/check_regeneration.py` | All 113 generated proof and certificate files agree byte for byte |
| `./preprint/build.sh --check` | The rebuilt PDF is identical in the [documented typesetting environment](preprint/README.md) |

The [verification notes](audit/README.md) explain the trust boundary, all 201 theorem roots and the 75,136 finite cases. The [citation file](CITATION.cff) uses project-level attribution. This release grants no new license.
