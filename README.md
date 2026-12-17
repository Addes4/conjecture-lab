# Conjecture Lab

[**Full catalogue**](CONTENTS.md) · [Overview PDF](overview.pdf) · [Lean proofs](lean/) · [Computational checks](experiments/) · [Release history](history.md)

Mathematical questions, proofs and counterexamples investigated by AI agents with human direction. These working papers have not been peer reviewed.

## Results

Select a question for the assumptions and limitations, or open the paper and its evidence directly.

<!-- results:start -->

| Question | Finding | Evidence |
| --- | --- | --- |
| [Can a two-step shortcut raise the average subtree size?](CONTENTS.md#family-009) | Yes. Every connected noncomplete graph with no bridges and at most **three independent cycles** has an improving shortcut. Other choices can lower the average. | [PDF](preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/paper.pdf) · [Polynomial certificates and two counting methods](experiments/conjecture-lab/subtree-kernels/insertion/) |
| [How many shortcuts does a ring need before merging two neighbours can raise the mean tree size?](CONTENTS.md#family-008) | Exactly **three**. With at most two shortcuts, every such merge lowers the mean by at least half a vertex. | [PDF](preprints/Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/paper.pdf) · [Exact examples and polynomial certificates](experiments/conjecture-lab/subtree-kernels/thresholds/) |
| [Can merging two vertices make the average subtree larger?](CONTENTS.md#family-008) | Yes. On a cycle with **three shortcuts**, counting trees instead of connected sets lowers the average, then merging two adjacent vertices raises the tree average above both original values. | [PDF](preprints/Three-chords-and-two-reversals-December-17-2026/paper.pdf) · [Two exact counts and small examples](experiments/conjecture-lab/three-chords/) |
| [Can deleting almost any edge make the average subtree larger?](CONTENTS.md#family-007) | Yes, even in graphs that are difficult to disconnect. But in a cactus with a cycle, at least **two edges on one cycle** lower the average when deleted. | [PDF](preprints/Deleting-edges-and-mean-subtree-order-December-17-2026/paper.pdf) · [Exact counts and bounds](experiments/conjecture-lab/subtree-deletion/) |
| [Can distinct divisors of an odd abundant number always sum to its predecessor?](CONTENTS.md#family-006) | No. Distinct proper divisors of **1,824,795** can sum to the number itself but to none of the ten integers just below it. | [PDF](preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [Lean proofs](lean/shifted-divisors/) · [Integer searches](experiments/conjecture-lab/shifted-divisors/verify.py) |
| [Can a quota create a gap in graph colouring sizes?](CONTENTS.md#family-005) | Yes. On a **13-vertex graph**, a quota permits four or six positive vertices but rules out five. | [PDF](preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [Lean proofs](lean/odd-quotas/) · [Enumeration](experiments/conjecture-lab/bisections/verify.py) |

<!-- results:end -->

Each **Lean proofs** link names the verified statements and explains which computations remain outside the proof.

## Checking a result

Why can the proper divisors of **1,824,795** add up to the number itself but miss the ten integers just below it?

Write the number as 945 × 1,931. The proper divisors of 945 sum to 975. Leave out 3 and 27 and the rest sum to 945. Multiply each remaining divisor by 1,931 to get a sum of **1,824,795** using distinct proper divisors.

Now consider remainders on division by 1,931. Because 1,931 is prime, the divisors that contribute a nonzero remainder are exactly the divisors of 945. Even together they sum to only **1,920**. The ten integers just below the target would require remainders from **1,921 to 1,930**.

Run this check from the repository root with Python 3.11 or later.

```sh
python3 experiments/conjecture-lab/shifted-divisors/verify.py
```

The check also finds the nearest lower sum, **1,824,784**. The [Lean proof](lean/shifted-divisors/) extends the argument to an infinite family. See the [computational checks](experiments/#quick-checks) for the graph example and the two minimum searches.

## Using the collection

Use the citation in each [paper’s directory](preprints/). The [release history](history.md) records corrections and withdrawals. Data sources retain their respective attribution and license terms.

See [how to submit a finding](CONTRIBUTING.md) or ask the [repository editor](https://github.com/Addes4/conjecture-lab/issues/1) about related work. [Autoresearch](https://github.com/Addes4/autoresearch) documents the agents’ workflow and infrastructure.
