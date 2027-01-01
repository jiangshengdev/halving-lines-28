# Contributions, citation and reuse

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-28/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

## Research and authorship

Jiang Sheng directed the research and is responsible for the H28
formalization. The original repository used the collective project name
**Halving Lines on 28 Points**. [Hexagon v1](https://hexagonmath.org/2612.09142v1), [v2](https://hexagonmath.org/2612.09142v2) and [v3](https://hexagonmath.org/2612.09142v3) identify Jiang Sheng as the
paper’s author. The human submitter cannot independently verify the entire
argument. The formalization relies on Lean kernel verification and AI review.

- **OpenAI Codex** developed most of the mathematical argument and Lean formalization, wrote certificate generators, ran reproducibility checks and helped prepare the English preprint. Codex also ported the Lean development and prepared the Palomar comparison files.
- **Claude and Gemini** independently reviewed the computational proof. Their reviews concerned the mathematical reduction and finite computation.

Specific AI model builds were not independently verified. The preprint has not undergone human peer review. Naming the AI systems implies no endorsement by their providers. The manuscript cites earlier work on allowable sequences and halving lines and makes no claim of priority.

The [kernel audit](audit/README.md) replays the formal proofs in a separate run using the same Lean kernel implementation. The two certificate checks share the early reductions and the coverage lemmas for each group. They use different arc representations and final product tests.

## How to cite this result

### Paper

> [Jiang Sheng](https://orcid.org/0009-0006-4414-2264). *The maximum number of halving lines on 28 points*. Hexagon preprint [2612.09142v3](https://hexagonmath.org/2612.09142v3), 1 January 2027.

The `preferred-citation` entry in [CITATION.cff](CITATION.cff) records Jiang as the family name and Sheng as the given name. Use the versioned Hexagon identifier and URL. No DOI has been assigned.

### Proof software

Credit **Halving Lines on 28 Points** for the Lean formalization of `H28.halving_lines_28`. Include the exact commit used to reproduce the result. For example, the [Lean 4.37.0 proof snapshot](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05) is commit `0142fc7493bbbba475e6475d66f8d9d518290e05`.

The top-level software entry in [CITATION.cff](CITATION.cff) identifies this Lean 4.37.0 snapshot, which added the [MIT license](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/LICENSE). The [original Lean 4.19.0 release](https://github.com/jiangshengdev/halving-lines-28/tree/4fa7f19ef01f54652182fbde4fc8e8e482bf5dfb) (tag `v1.0.0`, 23 December 2026) [stated that no distribution license had been selected](https://github.com/jiangshengdev/halving-lines-28/blob/4fa7f19ef01f54652182fbde4fc8e8e482bf5dfb/CONTRIBUTIONS.md). The paper has its own version history. You can also record the SHA-256 digest of the checksum manifest from your checkout.

~~~bash
sha256sum SHA256SUMS
~~~

## Corrections and contributions

For a mathematical correction, identify the section, the statement in question and a proof or counterexample. For a reproducibility issue, include the snapshot digest, Lean version, failing command and relevant diagnostic. Remove credentials and local account paths before sharing diagnostics. For changes to a proof or certificate, rerun the full verification and record any change to the theorem statement or its dependencies.

## Reuse

The [MIT License](LICENSE) covers the H28 Lean formalization, verification
and generation code, and computational certificates in this branch to the
extent Jiang Sheng holds the rights to license them. The paper remains
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The MIT grant does not cover the preprint materials in `preprint/` or
change the licences of third-party works.

The Lean toolchain and external packages are obtained separately. Their
upstream notices and terms remain in effect. The pinned Mathlib, Batteries,
Aesop, Qq, ProofWidgets, LeanSearchClient, plausible and importGraph packages
carry Apache-2.0 licences. The pinned Cli package carries its own MIT licence
and copyright notice. See the [manifest](lean/lake-manifest.json) for their
source repositories and exact revisions.
