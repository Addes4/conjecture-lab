# Weakly external colourings with a vertex-set quota: proof map

[Published manuscript](../../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [entry point](QuotaProofs.lean) · [original Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5)

This follow-up formalizes the paper's graph assertions and proves the minimum order by a different argument from the published census. It does not rely on nauty, a list of isomorphism classes or the census totals. The [minimum proof guide](Quota/Minimum/README.md) explains the coverage certificates.

The namespace is `Sidep.Quota`. The positive class is a `Finset` of vertices. A vertex of degree $d$ may have at most $(d+1)/2$ neighbours of its own sign, using natural-number division. `attainable` records the number of positive vertices, not the charge: size $s$ is charge $2s-n$. `interval` requires nonemptiness and all intermediate sizes.

## Declarations

| Declaration | Claim |
|---|---|
| `odd_region_reduction` | For any complement-closed family on a finite set, all eligible quotas reduce to the unrestricted case and odd regions with minimum eligible budget. |
| `graph_reduction` | This equivalence holds for the weakly external colourings of any finite simple graph. |
| `Witness.graph`, `Witness.region` | The thirteen symmetric loop-free rows and the nine marked vertices in Theorem 1. |
| `Witness.four`, `Witness.six` | The specified sets of size 4 and 6 satisfy every vertex constraint and spend at most 4 in the region. |
| `Witness.not_five` | No set of size 5 meets both conditions. The proof derives integer inequalities for the actual neighbour sets. A closed arithmetic lemma uses `decide +kernel` over thirteen binary indicators. |
| `Witness.counterexample` | The graph has maximum degree at most 5, the region has size 9, the budget 4 is eligible and the restricted spectrum is not an interval. |
| `Witness.refute_universal` | The universal assertion already fails on the vertex type `Fin 13`. |
| [`Witness.theorem_one`](Quota/Threshold.lean) | Theorem 1 including maximum degree **equal** to five, witnessed at vertex 2. |
| [`Witness.histogram_spec`, `Witness.table1`, `Witness.total_counts`](Quota/Counts.lean) | A bijection with 8,192 binary assignments and a kernel-checked histogram. All six nonzero rows, the minimum spend in each, all other sizes excluded, 264 legal and 132 quota-feasible colourings. |
| [`Witness.restricted_sizes`, `Witness.restricted_charges`](Quota/Counts.lean) | Sizes 4, 6, 7 and 8 and charges −5, −1, 1 and 3 are exactly the possibilities under the quota. |
| [`Blocks.block_lemma`, `Blocks.forbidden`](Quota/Blocks.lean) | Lemma 2 for any finite partition satisfying the block hypotheses, including the allowed internal edges between terminals. |
| [`Prism.counterexample`](Quota/Prism.lean) | The explicit two-ring graph: order, degrees, connectivity by reachability, two-colouring, region and quota. `lower_endpoint`, `upper_endpoint` and `forbidden` give the gap for all $r\ge3$. |
| [`Prism.drawing`, `Prism.planar`](Quota/Planar.lean) | An embedding in the real plane. A `PlaneDrawing` has injective positions and continuous embedded paths, reversal compatibility, exact vertex incidence and exact intersection of distinct edge images. The closing arcs in this drawing are parabolas. |
| [`Prism.theorem_three`](Quota/Threshold.lean) | Theorem 3 for every even $r\ge4$ with Mathlib `Connected` and `IsBipartite`, the planar drawing, order $6r$, degrees, quota and both witnesses. |
| [`subcubic_all_quotas`](Quota/Subcubic.lean) | Theorem 4 for every finite simple graph of maximum degree at most three, without a connectivity assumption. The proof optimizes star assignments, exchanges along alternating paths, bounds the number of movable leaves and establishes both inward steps. |
| [`sharp_degree`](Quota/Threshold.lean) | Four is the least possible maximum degree of any graph failing the interval property. |
| [`Minimum.through_twelve`, `Minimum.lower_bound`, `Minimum.minimum_order`](Quota/Minimum.lean) | Every finite graph of maximum degree at most five with at most twelve vertices has the property, including empty graphs and isolates. Together with the witness, thirteen is least. |

## Reproduction

Use a clean checkout with the checked-in Lean 4.36.0 toolchain and Mathlib v4.36.0 manifest. From this directory, fetch the pinned dependencies if necessary and build the default target:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
```

`QuotaProofs.lean` imports the proof modules and runs `#print axioms` on the principal conclusions. The clean Linux build passed with zero warnings. All ten reports in the entry point returned `[propext, Classical.choice, Quot.sound]`. Use the generated `Case*.lean` files as included; the C++ and Python hint generators are **not** dependencies of the proof. The certificate checks do not use `native_decide`.

**Scope boundary:** the graph counts in the published Table 2, the distributed job totals and negative-control observations are still experimental results. The mathematical minimum is addressed directly by a universal finite-graph theorem, rather than by equating the size of an external search with coverage.

## Reproduction record

Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project was checked from clean sources on Linux and macOS with pinned dependencies. The build reported 48 axiom checks including repeats.

Source digest `730d0acf352f6056cb502a1790cad05ffcf77c2a3033331f06f159466231de9c`. Include all tracked Lean files in this project, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Sort by project-relative path as UTF-8 text. For each file feed the path, a zero byte and the raw SHA-256 of its contents to one SHA-256 computation.
