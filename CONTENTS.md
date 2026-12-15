# Manuscript map

[Overview PDF](overview.pdf) · [Release history](history.md) · [How to check a result](README.md)

<a id="family-001"></a>

## 001. Compute verification from aggregate telemetry

*Statistical signal processing · Machine learning · AI governance*

Can an observer distinguish training from inference without seeing model weights, code or user data? The first paper asks how a detector behaves when the workload mix changes. The second asks how much information separate meters discard.

### [What survives aggregation?](preprints/What-survives-aggregation-December-15-2026/paper.pdf)

Changing the inference batch size on one of four GPUs produced more variation in GPU activity than switching one GPU to training. This held in **48 of 48 matched comparisons**. The median increases over uniform inference were 14.03 and 0.73 percentage points, respectively.

**Evidence.** We recalculated this comparison from saved counter readings. The comparisons share two hardware allocations. A separate simulation using current traces found that combining meter outputs could bias classification in either direction across recording campaigns. Neither experiment measured an entire facility.

[Source and citation](preprints/What-survives-aggregation-December-15-2026/) · [Recheck the comparison](experiments/compute-fingerprint/check_spread.py) · [Data and replication](experiments/compute-fingerprint/research/)

### [What separate meters cannot recover](preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

Two signals of equal energy can reinforce or cancel each other. Separate energy readings cannot distinguish those cases. The paper derives sharp bounds on the combined energy, a minimax reconstruction error and a second-moment law for independent centered sources.

**Evidence.** A written mathematical argument with numerical checks. The bounds concern measurement error. Classifier accuracy is a separate empirical question. The paper has no formal proof verification.

[Source and citation](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Scaling experiment](experiments/compute-fingerprint/interference.py) · [Results](experiments/compute-fingerprint/research/interference.json) · [Numerical checks](experiments/compute-fingerprint/test_research.py)

<a id="family-002"></a>

## 002. Demand and adverse selection in prediction markets

*Market microstructure · Applied statistics*

A trader offers to sell a contract for 55 cents. A buyer looks likely to arrive. Should the trader withdraw the offer? That depends on what the contract will be worth after the trade.

### [Which side gets hit, and does it cost the maker?](preprints/Which-side-gets-hit-December-15-2026/paper.pdf)

Prices of related contracts helped predict whether a trade would reach a quote. Among **742 windows in which exactly one side was reached**, adding the direction of price differences raised day-weighted accuracy from 70.5% to 76.9%. A trader cannot identify those windows in advance.

The economic result was inconclusive. Across 3,034 observed transactions, the more elaborate withdrawal rule changed the gross 30-second value by **−0.014 cents per original transaction** relative to the local rule. The 95% block interval ran from −0.038 to +0.009 cents.

**Evidence.** We refitted the models using the released observations and recalculated the economic comparison. The directional test was exploratory. The 30 test dates do not reveal an individual order’s place in the queue or its realized profit.

[Source and citation](preprints/Which-side-gets-hit-December-15-2026/) · [Data and replication](experiments/market-paradox/maker/) · [Check the saved results](experiments/market-paradox/maker/audit.py)
