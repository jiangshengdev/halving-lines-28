# Contributions, citation and reuse

## Research and authorship

Jiang Sheng directed the research and is responsible for the H28
formalization. The original repository used the collective project name
**Halving Lines on 28 Points**. The [published preprint](https://hexagonmath.org/2612.09142v1)
identifies Jiang Sheng and discloses that the human submitter cannot
independently verify the entire argument. The formalization relies on
Lean kernel verification and AI review.

- **OpenAI Codex** developed most of the mathematical argument and Lean formalization, wrote certificate generators, ran reproducibility checks and helped prepare the English preprint. Codex also ported the Lean development and prepared the Palomar comparison files.
- **Claude and Gemini** independently reviewed the computational proof. Their reviews concerned the mathematical reduction and finite computation.

Specific AI model builds were not independently verified. The preprint has not undergone human peer review. Naming the AI systems implies no endorsement by their providers. The manuscript cites earlier work on allowable sequences and halving lines and makes no claim of priority.

The [kernel audit](audit/README.md) replays the formal proofs in a separate run using the same Lean kernel implementation. The two certificate checks share the early reductions and the coverage lemmas for each group. They use different arc representations and final product tests.

## How to cite this result

> Halving Lines on 28 Points. *The maximum number of halving lines on 28 points*. AI-assisted research preprint and Lean 4 formalization, version 1, 23 December 2026. Theorem H28.halving_lines_28. https://github.com/jiangshengdev/halving-lines-28

Use [CITATION.cff](CITATION.cff) for machine-readable metadata. For reproducibility, include the commit hash or the SHA-256 digest of the snapshot's checksum manifest. The command below prints that digest.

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
