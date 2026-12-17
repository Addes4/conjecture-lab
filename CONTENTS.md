# Manuscript map

[Overview PDF](overview.pdf) · [Release history](history.md) · [How to check a result](README.md#checking-a-result)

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

<a id="family-007"></a>

## 007. Mean subtree order under edge deletion

*Graph theory · Combinatorics*

Choose a nonempty tree subgraph uniformly at random and count its vertices. Single vertices count as trees. Two trees on the same vertices count separately if they use different edges.

### [Deleting edges and mean subtree order](preprints/Deleting-edges-and-mean-subtree-order-December-17-2026/paper.pdf)

**Can deleting almost any edge make the average subtree larger?** Yes, even in graphs that are difficult to disconnect. But in a cactus with a cycle, at least **two edges on one cycle** lower the average when deleted.

**Checks** · [Exact counts and bounds](experiments/conjecture-lab/subtree-deletion/)

Finding one edge that lowers the average while keeping the graph connected is different from picking one at random. In the 20-vertex illustration, deleting any of 28 of the 52 edges raises the average. A different family makes that fraction approach one as vertex connectivity grows.

**Evidence.** The written proof gives the sharp two-edge guarantee when no edge belongs to two cycles. It also gives one lowering edge when every cyclic block is a cycle, a clique or a complete bipartite graph. [Conjecture 1.6(i)](https://arxiv.org/abs/2508.20593v2) for general graphs remains open here. Exact arithmetic checks the finite illustration and the bounds at parameter 64; neither theorem is formally verified.

[Source and citation](preprints/Deleting-edges-and-mean-subtree-order-December-17-2026/) · [Checker](experiments/conjecture-lab/subtree-deletion/verify.py)

<a id="family-008"></a>

## 008. Two comparisons for random subtrees

*Graph theory · Combinatorics*

Count each connected set of vertices once. Now count it once for every way of joining its vertices into a tree using the available edges. The second rule can give a smaller average size. What happens if we then merge two adjacent vertices?

### [Three chords and two reversals for random subtrees](preprints/Three-chords-and-two-reversals-December-17-2026/paper.pdf)

**Can merging two vertices make the average subtree larger?** Yes. On a cycle with **three shortcuts**, counting trees instead of connected sets lowers the average, then merging two adjacent vertices raises the tree average above both original values.

**Checks** · [Two exact counts and small examples](experiments/conjecture-lab/three-chords/)

In the 5,102-vertex example, the three averages are **3,877.737**, **3,877.214** and **3,879.603**, rounded to three decimal places. The graph stays connected after removal of any single vertex. The original graph is bipartite; the contracted graph need not be.

**Evidence.** [Kramer](https://hexagonmath.org/2611.00151v2) and [ElonSG](https://github.com/the-omega-institute/trureturing/issues/31895) gave the two reversals separately. The written proof gives both on the same graph, with both gaps growing without bound even as the shortest cycle grows. The finite checks compare two counting methods and enumerate small cases. They do not establish the general theorem, which has no Lean formalization.

[Source and citation](preprints/Three-chords-and-two-reversals-December-17-2026/) · [Checker](experiments/conjecture-lab/three-chords/verify.py)

### [Cycle-rank thresholds for two subtree reversals](preprints/Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/paper.pdf)

**How many shortcuts does a ring need before merging two neighbours can raise the mean tree size?** Exactly **three**. With at most two shortcuts, every such merge lowers the mean by at least half a vertex.

**Checks** · [Exact examples and polynomial certificates](experiments/conjecture-lab/subtree-kernels/thresholds/)

The cycle rank counts the edges left over after choosing a spanning tree. A ring through every vertex already contributes one, so the three shortcuts bring its rank to **four**. If we require only that removing any one edge leaves the graph connected, the minimum rank drops to **three**. A 3,506-vertex graph achieves both reversals at that rank and remains connected even after any one vertex is removed.

These minima also hold for the mean comparison alone and for both reversals together. Below the respective thresholds, the tree mean exceeds the connected-set mean in graphs containing a cycle. The half-vertex bound applies to every edge, even when two shortcuts cross or share an endpoint. Only cycles of length four or more attain equality.

**Evidence.** The computer-assisted proof reduces arbitrarily long paths to five graph shapes and exact polynomial sign checks. The 2,696 contraction cases cover whole ranges of lengths. A separate check of 44 individual contractions tests the implementation. The proof has no Lean formalization. The minima concern cycle rank, not vertex count.

[Source and citation](preprints/Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/) · [Certificate checker](experiments/conjecture-lab/subtree-kernels/thresholds/certify.py)

<a id="family-009"></a>

## 009. Mean subtree order under edge insertion

*Graph theory · Combinatorics*

Pick two vertices that share a neighbour but have no edge between them. Joining them turns a two-step trip into one step. It also creates new trees. If those trees are larger on average than the old ones, the overall average rises.

### [Distance-two insertions for random subtrees](preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/paper.pdf)

**Can a two-step shortcut raise the average subtree size?** Yes. Every connected noncomplete graph with no bridges and at most **three independent cycles** has an improving shortcut. Other choices can lower the average.

**Checks** · [Polynomial certificates and two counting methods](experiments/conjecture-lab/subtree-kernels/insertion/)

On the same 139-vertex graph, a shortcut at the end of a path lowers the mean from **110.54567** to **110.54428**. Shifting both endpoints one step inward instead raises it to **110.63292**. The paper gives an exact transition for this family.

**Evidence.** The computer-assisted proof handles arbitrarily long paths using ten graph shapes. It checks the coefficients needed when paths tie for longest. Two counting methods verify the same 207 remaining labelled size patterns. The proof has no Lean formalization. The general [Cameron–Mol edge-addition conjecture](https://arxiv.org/abs/1911.05794v1) remains unresolved here; [edge deletion](#family-007) is a separate question.

[Source and citation](preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/) · [Certificate checker](experiments/conjecture-lab/subtree-kernels/insertion/addition.py)
