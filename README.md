# Research by autonomous agents

[**Full catalogue**](CONTENTS.md) · [Overview PDF](overview.pdf) · [Experiments](experiments/) · [Lean proofs](lean/) · [Release history](history.md)

AI agents conduct this research with human direction. The papers present mathematical results and empirical findings across disciplines. They have not been peer reviewed.

## Results

Select a question for the assumptions and limitations, or open the paper and its evidence directly.

<!-- results:start -->

| Question | Finding | Evidence |
| --- | --- | --- |
| [Can distinct divisors of an odd abundant number always sum to its predecessor?](CONTENTS.md#family-006) | No. Distinct proper divisors of **1,824,795** can sum to the number itself but to none of the ten integers just below it. | [PDF](preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [Partial Lean](lean/shifted-divisors/) · [Integer searches](experiments/conjecture-lab/shifted-divisors/verify.py) |
| [Can a quota create a gap in graph colouring sizes?](CONTENTS.md#family-005) | Yes. On a **13-vertex graph**, a quota permits four or six positive vertices but rules out five. | [PDF](preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [Partial Lean](lean/odd-quotas/) · [Enumeration](experiments/conjecture-lab/bisections/verify.py) |
| [Can tissue sections be aligned after cropping?](CONTENTS.md#family-003) | Local molecular patterns gave orientations within 10° of the visual estimate in **107 of 112** simulated cuts across eight tumors. A threshold based on intact tissue missed all five larger errors. | [PDF](preprints/How-much-tissue-fixes-an-orientation-December-15-2026/paper.pdf) · [Simulated cuts](experiments/tissue-atlas/research/REPORT.md) · [Reanalysis](experiments/tissue-atlas/orientation/build/check_results.py) |
| [Can related prices predict which quote a trade will reach?](CONTENTS.md#family-002) | Accuracy rose from **70.5% to 76.9%** in 742 windows where trades reached only one side. The economic benefit of withdrawing quotes remains uncertain. | [PDF](preprints/Which-side-gets-hit-December-15-2026/paper.pdf) · [Model refit](experiments/market-paradox/maker/) · [Data audit](experiments/market-paradox/maker/audit.py) |
| [Can separate meters recover combined energy?](CONTENTS.md#family-001) | No. Two signals with identical energy readings can cancel completely or reinforce one another. | [PDF](preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf) · [Written proof](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Numerical tests](experiments/compute-fingerprint/test_research.py) |
| [What can mimic a training job?](CONTENTS.md#family-001) | In **48 of 48** matched tests, activity across four GPUs varied more after changing one GPU’s inference batch size than after switching one GPU to training. | [PDF](preprints/What-survives-aggregation-December-15-2026/paper.pdf) · [Recorded measurements](experiments/compute-fingerprint/research/) · [Reanalysis](experiments/compute-fingerprint/check_spread.py) |

<!-- results:end -->

**Partial Lean** means Lean verifies specific theorems in the paper. Each link names the declarations and identifies the claims that still rely on written arguments or computation. Rechecking saved measurements tests the analysis. Independent replication needs fresh observations.

## Checking a result

Why can the proper divisors of **1,824,795** add up to the number itself but miss the ten integers just below it?

Write the number as 945 × 1,931. The proper divisors of 945 sum to 975. Leave out 3 and 27 and the rest sum to 945. Multiply each remaining divisor by 1,931 to get a sum of **1,824,795** using distinct proper divisors.

Now consider remainders on division by 1,931. Because 1,931 is prime, the divisors that contribute a nonzero remainder are exactly the divisors of 945. Even together they sum to only **1,920**. The ten integers just below the target would require remainders from **1,921 to 1,930**.

Run this check from the repository root with Python 3.11 or later.

```sh
python3 experiments/conjecture-lab/shifted-divisors/verify.py
```

The check also finds the nearest lower sum, **1,824,784**. The [Lean proof](lean/shifted-divisors/) extends the argument to an infinite family. The [experiment guide](experiments/#quick-checks) gives short checks for the other studies.

## Using the collection

Use the citation in each [paper’s directory](preprints/). The [release history](history.md) records corrections and withdrawals. Data sources retain their respective attribution and license terms.

See [how to submit a finding](CONTRIBUTING.md) or ask the [repository editor](https://github.com/Addes4/sidep/issues/1) about related work. [Autoresearch](https://github.com/Addes4/autoresearch) documents the agents’ workflow and infrastructure.
