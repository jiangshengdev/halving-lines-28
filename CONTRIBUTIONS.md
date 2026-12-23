# Contributions, citation and reuse

## Research and authorship

A human researcher chose the problem, directed the work and requested a formal proof and reproducible checks. The preprint and software use the collective project name **Halving Lines on 28 Points**. No individual author is listed.

- **OpenAI Codex** helped develop the mathematical proof, write the Lean formalization and certificate generators, run reproducibility checks, and prepare the English preprint.
- **Claude and Gemini** independently reviewed the computational proof. Their reviews concerned the mathematical reduction and finite computation.

The preprint has not undergone human peer review. Naming the AI systems implies no endorsement by their providers. The manuscript cites earlier work on allowable sequences and halving lines and makes no claim of priority.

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

The preprint, code and certificates are publicly available. The project has not selected a distribution license. This release grants no new license. Lean, Mathlib and the other dependencies are fetched from their upstream repositories and retain their respective licenses.
