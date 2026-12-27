# Verification record

The principal statement is [`H28.halving_lines_28`](../lean/H28/Plane.lean). Its expanded type contains no constants in the project namespace. It says that 63 is the greatest attainable cardinality of the full set of distinct halving lines. No restriction on slopes, the convex hull, a search space or the validity of an external table appears among the hypotheses.

## What was checked

Run [`./verify.sh`](../verify.sh) from the repository root. Each verification uses a new temporary project. It copies only the Lean inputs, downloads all nine dependencies at the revisions in [lake-manifest.json](../lean/lake-manifest.json), and checks their revisions and tracked files before and after building. The verification build sets `LEAN_NUM_THREADS=2`. The Mathlib cache supplies artifacts for the locked dependencies. All project modules build from source. The tested toolchain is Lean 4.37.0, commit prefix `8ace68f13a4e`, on Linux x86-64. The SHA-256 of the Linux toolchain archive `lean-4.37.0-linux.tar.zst` used for these checks was `7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43`. Mathlib is pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

| Receipt | What a clean run reproduces |
| --- | --- |
| [inputs.txt](inputs.txt) | Digest of the 213 inputs, covering 104 original project modules, Challenge, Solution, the Comparator config, three audit files, 100 binary tables and three toolchain or Lake files |
| [axioms.txt](axioms.txt) | Theorem statements and all 201 `#print axioms` results from [Audit.lean](../lean/Audit.lean) |
| [routes.txt](routes.txt) | The statement and proof dependencies checked by [Routes.lean](../lean/audit/Routes.lean) |
| [replay.txt](replay.txt) | Empty-environment kernel replay of 15,479 declarations and all 201 named theorem roots |
| [regeneration.txt](regeneration.txt) | Separate optional reconstruction of 113 generated files, totaling 21,455,099 bytes |

The [runner](../lean/tools/verify.py) sorts proof input paths relative to `lean/` in lexicographic order. It hashes lines consisting of the lower-case file SHA-256, two spaces, the relative path and a newline. [SHA256SUMS](../SHA256SUMS) covers the full snapshot except itself. These hashes detect changes against a known digest. They are unsigned.

## Kernel replay

[Replay.lean](../lean/Replay.lean) imports the compiled declarations as data and traverses dependencies of the root statements and proofs, including inductive blocks. It resubmits them in module order to an empty environment in a separate Lean process. Missing declarations, unsafe or partial dependencies, non-theorem roots and any unlisted axiom cause failure. The replay uses Lean's own kernel. It provides an independent run of that kernel and shares the same implementation.

The axiom sets agree for every root between elaboration and replay.

| Transitive axioms | Theorem roots |
| --- | ---: |
| None | 7 |
| `propext`, `Classical.choice` | 2 |
| `propext`, `Quot.sound` | 1 |
| `propext`, `Quot.sound`, `Classical.choice` | 191 |

The principal theorem belongs to the last row. The proof uses no additional axioms, admitted results or native evaluation as a proof oracle. The [second proof](../lean/H28/Second.lean) uses normalized physical columns and a different product test. It shares the sweep, deletion argument, group-length bounds and one-group inclusion lemmas with the first proof.

## Finite part

The [projection model](../lean/H28/Finite/Model.lean) permits empty columns and all allowed increasing adjacent exchanges. [DataLoader.lean](../lean/H28/Finite/DataLoader.lean) reads each binary table as a little-endian natural number. For export the elaborator assembles this number from at most 512-byte literals with shifts and addition. [Bytes.lean](../lean/H28/Finite/Bytes.lean) proves that the doubling algorithm for repeating blocks satisfies the one-block recurrence. That recurrence avoids a large integer division in the evaluation of masks. Lean verifies the inequalities and containment statements using these numerals. The generator and the CSV are unnecessary for kernel replay.

The [occupancy theorem](../lean/H28/Finite/Occupancy.lean) establishes both inclusion and attainability in the relaxed model for nine oriented bands. After identifying reflected orientations, the six bands have 10, 8, 16, 222, 4 and 176 records. The [CSV](../lean/finite/occupancy.csv) lists those 436 records. In its six gate columns, digits are one-based local gate indices and a dash means the empty set. The [census](../lean/H28/Finite/Reasons.lean) tests failures in this order.

| First failure | Combinations |
| --- | ---: |
| Central count | 37,440 |
| Collision at gate 13 | 37,622 |
| Collision at gate 12 | 70 |
| Collision at gate 14 | 4 |
| Survive | 0 |
| **Total** | **75,136** |

To regenerate the certificate files without editing the checkout, run these optional commands from the repository root.

```bash
set -o pipefail
python3 -I -B -S lean/tools/check_regeneration.py | diff -u audit/regeneration.txt -
```

The first generator computes the profiles from the exchange rules before comparing with the CSV. The second encodes a path for each record. A separate generator uses the CSV to rebuild the alternative product check. Successful comparison produces no diff.

The checks concern formal statements, their proofs and the recorded computations. They do not establish the accuracy of every explanatory sentence, priority, or peer review.
