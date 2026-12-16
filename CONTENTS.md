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

<a id="family-003"></a>

## 003. Orientation of incomplete tissue sections

*Spatial statistics · Computational imaging*

Two tissue sections can overlap closely even when one is upside down. How much evidence supports a proposed alignment, and does it survive a cut?

### [How much tissue fixes an orientation?](preprints/How-much-tissue-fixes-an-orientation-December-15-2026/paper.pdf)

The paper computes the smallest fraction of regional weight that must be removed for a competing orientation to tie or beat a fitted one. Across 48 pairs, the median was **49.1% for molecular patterns and 5.0% for shape**. Both scores were evaluated at the molecular fit, a choice that favors the molecular score.

When the authors simulated diagonal cuts and fitted the sections again, local molecular votes came within 10° of the visual reference in **107 of 112 trials**, compared with 46 for a method based on molecular centers. All five larger errors occurred despite intact deletion radii above 35%.

**Evidence.** We checked the proof for fixed regional scores and a finite set of competitors, reproduced both grids and recalculated the refit analysis. Cropping changes the regions themselves. The 112 trials reuse eight tumors and rely on visually estimated reference points.

[Source and citation](preprints/How-much-tissue-fixes-an-orientation-December-15-2026/) · [Deletion calculations and checks](experiments/tissue-atlas/orientation/) · [Data and replication](experiments/tissue-atlas/research/REPORT.md)

<a id="family-005"></a>

## 005. Vertex-set quotas in weakly external colourings

*Graph theory · Combinatorics*

Colour the vertices of a graph positive or negative. Each vertex may have at most one more neighbour of its own sign than of the other sign. If two colourings obey this rule, can every intermediate number of positive vertices occur?

### [Weakly external colourings with a vertex-set quota](preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf)

For graphs of maximum degree at most five, the answer is yes under the local rule alone. A quota on a chosen set of vertices changes the answer. In a graph with 13 vertices, allow at most four positives among nine marked vertices. The possible totals are **4, 6, 7 and 8**. Every one of the eleven otherwise legal colourings with five positives puts all five inside the marked set.

**Evidence.** Lean verifies the counterexample to [Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5) and a reduction to odd-sized sets. We also enumerated all 8,192 colourings. The paper gives written proofs that the quota property holds through maximum degree three and can fail at four. The search for smaller examples provides computational evidence for minimality.

[Source and citation](preprints/A-gap-in-weakly-external-colourings-December-15-2026/) · [Lean statements](lean/odd-quotas/) · [Witness and search protocol](experiments/conjecture-lab/bisections/)

<a id="family-006"></a>

## 006. Sums of distinct divisors near their target

*Number theory · Additive combinatorics*

An integer is abundant if its positive divisors smaller than itself add up to more than the integer. For an odd abundant number, can some of those divisors always add up to one less than the number?

### [Sums of distinct divisors above and below n](preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf)

**1,824,795** answers [Robert Israel’s question](https://oeis.org/A125225) in the negative. Distinct proper divisors can sum to the number itself. The next attainable sum below it is **1,824,784**, leaving a gap of ten integers. For every prime $p>1921$, the first attainable sum below $945p$ falls short by exactly $p-1920$.

**Evidence.** Lean verifies the infinite family, the exact gap and the representation count identity under its stated hypothesis. Two searches agreed that all 3,629 smaller odd abundant integers can represent their predecessor. This minimality result is computational. The paper uses written arguments to estimate how often at least one nearby target can be reached.

[Source and citation](preprints/Divisor-sums-near-the-target-December-15-2026/) · [Lean statements](lean/shifted-divisors/) · [Minimum searches](experiments/conjecture-lab/shifted-divisors/verify.py) · [Representation tests](experiments/conjecture-lab/shifted-divisors/separation.py)
