# Manuscript map

[Overview PDF](overview.pdf) · [Release history](history.md) · [How to check a result](README.md)

<a id="family-001"></a>

## 001. Compute verification from aggregate telemetry

*Statistical signal processing · Machine learning · AI governance*

Can an observer distinguish training from inference without seeing model weights, code or user data? The first paper asks how a detector behaves when the workload mix changes. The second asks how much information separate meters discard.

### [What survives aggregation?](preprints/What-survives-aggregation-December-15-2026/paper.pdf)

Changing the inference batch size on one of four GPUs produced more variation in GPU activity than switching one GPU to training. This held in **48 of 48 matched comparisons**. The median increases over uniform inference were 14.03 and 0.73 percentage points, respectively.

**Evidence.** We recalculated this comparison from saved counter readings. The comparisons share two hardware allocations. A separate simulation using current traces found that combining meter outputs could bias classification in either direction across recording campaigns. Neither experiment measured an entire facility.

[Source and citation](preprints/What-survives-aggregation-December-15-2026/) · [Recheck the comparison](compute-fingerprint/check_spread.py) · [Data and replication](compute-fingerprint/research/) · [Offline dashboard](compute-fingerprint/Compute-Fingerprint.html)

### [What separate meters cannot recover](preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

Two signals of equal energy can reinforce or cancel each other. Separate energy readings cannot distinguish those cases. The paper derives sharp bounds on the combined energy, a minimax reconstruction error and a second-moment law for independent centered sources.

**Evidence.** A written mathematical argument with numerical checks. The bounds concern measurement error. Classifier accuracy is a separate empirical question. The paper has no formal proof verification.

[Source and citation](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Scaling experiment](compute-fingerprint/interference.py) · [Results](compute-fingerprint/research/interference.json) · [Numerical checks](compute-fingerprint/test_research.py)
