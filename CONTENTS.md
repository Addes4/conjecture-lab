# Manuscript map

[Overview PDF](overview.pdf) · [Release history](history.md) · [How to check a result](README.md#checking-a-result)

<a id="family-001"></a>

## 001. Compute verification from aggregate telemetry

*Statistical signal processing · Machine learning · AI governance*

Can an observer distinguish training from inference without seeing model weights, code or user data? The first paper asks how a detector behaves when the workload mix changes. The second asks how much information separate meters discard.

### [What survives aggregation?](preprints/What-survives-aggregation-December-15-2026/paper.pdf)

**What can mimic a training job?** In **48 of 48** matched tests, activity across four GPUs varied more after changing one GPU’s inference batch size than after switching one GPU to training.

**Checks** · [Recorded measurements](experiments/compute-fingerprint/research/) · [Reanalysis](experiments/compute-fingerprint/check_spread.py)

Relative to uniform inference, the median increases in the spread of GPU activity were 14.03 and 0.73 percentage points, respectively.

**Evidence.** We recalculated this comparison from saved counter readings. The comparisons share two hardware allocations. A separate simulation using current traces found that combining meter outputs could bias classification in either direction across recording campaigns. Neither experiment measured an entire facility.

[Source and citation](preprints/What-survives-aggregation-December-15-2026/)

### [What separate meters cannot recover](preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

**Can separate meters recover combined energy?** No. Two signals with identical energy readings can cancel completely or reinforce one another.

**Checks** · [Written proof](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Numerical tests](experiments/compute-fingerprint/test_research.py)

The paper derives sharp bounds on the combined energy, the smallest possible worst-case error in reconstructing it and a second-moment law for independent centered sources.

**Evidence.** A written mathematical argument with numerical checks. The bounds concern measurement error. Classifier accuracy is a separate empirical question. The paper has no formal proof verification.

[Source and citation](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Scaling experiment](experiments/compute-fingerprint/interference.py) · [Results](experiments/compute-fingerprint/research/interference.json)

<a id="family-002"></a>

## 002. Demand and adverse selection in prediction markets

*Market microstructure · Applied statistics*

A trader offers to sell a contract for 55 cents. A buyer looks likely to arrive. Should the trader withdraw the offer? That depends on what the contract will be worth after the trade.

### [Which side gets hit, and does it cost the maker?](preprints/Which-side-gets-hit-December-15-2026/paper.pdf)

**Can related prices predict which quote a trade will reach?** Accuracy rose from **70.5% to 76.9%** in 742 windows where trades reached only one side. The economic benefit of withdrawing quotes remains uncertain.

**Checks** · [Model refit](experiments/market-paradox/maker/) · [Data audit](experiments/market-paradox/maker/audit.py)

The comparison uses day-weighted accuracy after adding the direction of price differences. A trader cannot identify those windows in advance.

Across 3,034 observed transactions, the more elaborate withdrawal rule changed the gross 30-second value by **−0.014 cents per original transaction** relative to the local rule. The 95% block interval ran from −0.038 to +0.009 cents.

**Evidence.** We refitted the models using the released observations and recalculated the economic comparison. The directional test was exploratory. The 30 test dates do not reveal an individual order’s place in the queue or its realized profit.

[Source and citation](preprints/Which-side-gets-hit-December-15-2026/)

<a id="family-003"></a>

## 003. Orientation of incomplete tissue sections

*Spatial statistics · Computational imaging*

Two tissue sections can overlap closely even when one is upside down. How much evidence supports a proposed alignment, and does it survive a cut?

### [How much tissue fixes an orientation?](preprints/How-much-tissue-fixes-an-orientation-December-15-2026/paper.pdf)

**Can tissue sections be aligned after cropping?** Local molecular patterns gave orientations within 10° of the visual estimate in **107 of 112** simulated cuts across eight tumors. A threshold based on intact tissue missed all five larger errors.

**Checks** · [Simulated cuts](experiments/tissue-atlas/research/REPORT.md) · [Reanalysis](experiments/tissue-atlas/orientation/build/check_results.py)

The paper computes the smallest fraction of regional weight that must be removed for a competing orientation to tie or beat a fitted one. Across 48 pairs, the median was **49.1% for molecular patterns and 5.0% for shape**. Both scores were evaluated at the molecular fit, a choice that favors the molecular score.

After simulated diagonal cuts and refitting, a method based on molecular centers came within 10° in 46 of the same 112 trials. All five larger errors for the method that combines local molecular votes occurred despite deletion radii above 35% on intact tissue.

**Evidence.** We checked the proof for fixed regional scores and a finite set of competitors, reproduced both grids and recalculated the refit analysis. Cropping changes the regions themselves. The 112 trials reuse eight tumors and rely on visually estimated reference points.

[Source and citation](preprints/How-much-tissue-fixes-an-orientation-December-15-2026/) · [Deletion calculations and checks](experiments/tissue-atlas/orientation/)

<a id="family-005"></a>

## 005. Vertex-set quotas in weakly external colourings

*Graph theory · Combinatorics*

Colour the vertices of a graph positive or negative. Each vertex may have at most one more neighbour of its own sign than of the other sign. If two colourings obey this rule, can every intermediate number of positive vertices occur?

### [Weakly external colourings with a vertex-set quota](preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf)

**Can a quota create a gap in graph colouring sizes?** Yes. On a **13-vertex graph**, a quota permits four or six positive vertices but rules out five.

**Checks** · [Lean proofs](lean/odd-quotas/) · [Enumeration](experiments/conjecture-lab/bisections/verify.py)

For graphs of maximum degree at most five, the local rule alone permits every intermediate size. On the example graph, allow at most four positives among nine marked vertices. The possible totals become **4, 6, 7 and 8**. Every one of the eleven otherwise legal colourings with five positives puts all five inside the marked set.

**Evidence.** Lean verifies the counterexample to [Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5), the counts for all 8,192 colourings and the minimum of 13 vertices among graphs of maximum degree at most five. The quota property holds through maximum degree three and can fail at four, even for connected planar bipartite graphs. The proof of minimality is independent of the separate computational census.

[Source and citation](preprints/A-gap-in-weakly-external-colourings-December-15-2026/) · [Witness and search protocol](experiments/conjecture-lab/bisections/)

<a id="family-006"></a>

## 006. Sums of distinct divisors near their target

*Number theory · Additive combinatorics*

An integer is abundant if its positive divisors smaller than itself add up to more than the integer. A large total alone tells us little about which smaller sums we can reach.

### [Sums of distinct divisors above and below n](preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf)

**Can distinct divisors of an odd abundant number always sum to its predecessor?** No. Distinct proper divisors of **1,824,795** can sum to the number itself but to none of the ten integers just below it.

**Checks** · [Lean proofs](lean/shifted-divisors/) · [Integer searches](experiments/conjecture-lab/shifted-divisors/verify.py)

This answers [Robert Israel’s question](https://oeis.org/A125225). The next attainable sum below the example is **1,824,784**. For every prime $p>1921$, the first attainable sum below $945p$ falls short by exactly $p-1920$.

**Evidence.** Lean verifies that 1,824,795 is the least odd abundant exception, proves the infinite family and exact gap, and establishes the uniform bounds for nearby sums and the representation count identity under its stated hypothesis. Two separate searches found representations for all 3,629 smaller odd abundant integers. The descriptive search totals remain computational.

[Source and citation](preprints/Divisor-sums-near-the-target-December-15-2026/) · [Representation tests](experiments/conjecture-lab/shifted-divisors/separation.py)
