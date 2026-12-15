# When a convincing tumor reconstruction is wrong

**An exploratory reanalysis of HER2ST, not a clinical validation.** [Illustrated brief](Tissue-Atlas.pdf) · [Interactive study](http://127.0.0.1:7146/#study) · [Reproduction](#reproduction)

The most informative case was **D4**. Aligning the two planes on either side, a geometry-only fit rotated the tissue by −177.2°. It overlapped the reference footprint **better** than an orientation-constrained fit (Dice 0.939 vs 0.928). Yet its four H&E points were **4,561 µm** off in root mean squared distance, compared with **186 µm** for the constrained fit. The hidden expression measurements also favored the latter (mean Pearson r 0.230 vs 0.274). [Flank measurements](footprints.csv)

The practical recommendation is to check orientation separately from overlap, and to report **which tissue a confidence filter discards**. These are results from this implementation on one small cohort. They are not performance claims about the published methods cited below.

## What was observed

[Andersson et al., Nature Communications (2021)](https://doi.org/10.1038/s41467-021-26271-2) profiled eight HER2-positive breast tumors. [Supplementary Figure 1](https://media.springernature.com/full/springer-static/esm/art%3A10.1038%2Fs41467-021-26271-2/MediaObjects/41467_2021_26271_MOESM1_ESM.pdf) documents the design: A–D have six sections spaced 32 µm apart; E–H have three consecutive 16 µm sections. We use the release's numeric section suffixes as the within-tumor order, set each first section to z = 0, and never connect different donors. Spot pitch is 200 µm. A spot contains material from a neighborhood; this is not single-cell tracking.

**Data and attribution.** [Alma Andersson, Zenodo 4751624](https://doi.org/10.5281/zenodo.4751624), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [authors' repository](https://github.com/almaan/her2st). The `series/` derivative includes selected spots with positive non-target depth, a 44-gene panel, raw panel counts, normalized values, native coordinates, resized H&E and available pathologist labels. The four original archives were checked against their published MD5s in [her2.py](her2.py). Array positions use corrected `new_x`, `new_y` times the pitch; affine pixel calibration was fit separately per axis and image. Labels use the released metadata filename, rounded array coordinates and exact spot IDs. Missing and `undetermined` labels are not negatives.

There are **13,618 spots, 36 planes, 20 interior gaps and 6,778 held-out spot locations**. Each tumor contributes equally to the headline metrics even though section and spot counts differ. The same tumor contributes correlated planes and repeated transformations. The replication unit for generalization is a tumor, not a pixel, gene or rotation.

**Two different sources of landmarks and labels:** the original pathologist annotated *regions* on one plane per tumor (A1–F1, G2, H1). The four geometric [fiducials per plane](fiducials.csv) are separate visual estimates made by the assistant on resized 420 × 450 H&E grids before running the real-data alignment comparisons. They include corners, notches and internal features. They are not expert-adjudicated, independent-reader or microscopically exact ground truth. The registration algorithms do not see these marks. The marks provide a scoring frame and a coarse check for major orientation errors. Small RMSE differences should not be overinterpreted.

## 1. Hold out a whole molecular plane

For each interior plane, remove it from the registration graph. Register the remaining sections without reading the hidden plane's expression, footprint, H&E or labels. Form a continuous predictor from the immediate flanks in the left plane's coordinate system. **Only for scoring**, map the hidden probe locations to that frame by least-squares rigid registration of the four H&E fiducials. This evaluates a missing molecular plane conditional on localization; it does not predict a new section's footprint or scanner pose. [Implementation](study.mjs)

Expression is `log(1 + 10,000 × count / non-target library depth)` per spot. The 12 evaluation genes are **ERBB2, KRT19, COL1A1, DCN, CD74, IGKC, TRBC1, CD68, VWF, ACTA2, SPP1 and FASN**. All 12 are excluded from the alignment cost and the library-size denominator on every plane. The other 32 panel genes are listed in [her2.py](her2.py). Gene availability across the release was checked before fixing the panel. Evaluation-gene measurements on the *visible* flanks are the inputs to expression interpolation, not pose fitting.

Use the [weighted regional transport model](../README.md#registration-and-evaluation) with Huber fitting. The study tries center alignment and both principal-axis orientations, choosing the fit with highest retained transport mass without looking at landmarks. Compare geometry-only and geometry plus expression. The **±45° control was added after the flips were observed** and assumes similarly mounted slides. The smooth alternative follows the selected molecular initialization. The graph method joins adjacent and skip-one pairs of visible sections, fixes the first pose, and iteratively reconciles relative rotations and translations using four virtual anchors and Huber weights ([poses.mjs](poses.mjs)). Only the immediate flanks provide interpolated values. With two observed sections the graph adds no independent edge.

For each gene, evaluate Gaussian-kernel means with σ = 200 µm on each flank, then average the two predictions. The left-only control uses just one kernel estimate; the 180° control evaluates the molecular predictor at the opposite location about the left centroid. All probes are scored, including nine farther than 400 µm from at least one flank under the molecular fit. This kernel predictor is separate from the Explorer's illustrative volume samples. For overlap, rasterize the union of 150 µm-radius neighborhoods around spot centers on a 50 µm grid. This is a support envelope, not a histological segmentation or a physical capture disk.

| Method | Mean r | Mean absolute error | Adjacent H&E RMSE, µm |
|---|---:|---:|---:|
| Left only | 0.2537 | 0.5870 | — |
| Translation | 0.2756 | 0.5778 | 213.7 |
| Geometry OT | 0.2733 | 0.5781 | 152.9 |
| Geometry OT within ±45° | 0.2808 | 0.5762 | 152.9 |
| Expression OT | 0.2817 | 0.5758 | 150.9 |
| Compass-guided expression OT | 0.2810 | 0.5760 | 160.8 |
| Smooth expression OT | 0.2804 | 0.5761 | 150.2 |
| Rigid pose graph | 0.2822 | 0.5757 | 140.1 |
| Rotated field control | −0.0472 | 0.6799 | — |

Pearson r is computed across spots within each gene and gap, then averaged over genes, gaps and tumors, without Fisher transformation. MAE is on the transformed expression scale. The last column is a **separate test on 28 neighboring pairs with no plane removed**, averaging each tumor's landmark RMSE. The D4 example compares non-adjacent flanks and is not one of these pairs.

**What explained the apparent improvement?** Tumor D contributed two orientation errors (D2, D4). Removing D reduced the expression-over-geometry advantage from +0.0084 to +0.0010. Comparing expression with the post hoc constrained baseline gives +0.00088 (paired donor bootstrap 2.5th–97.5th percentiles −0.00034 to +0.00257; 10,000 seeded resamples). Omitting one scoring fiducial at a time put expression OT at 0.2789–0.2818. These sensitivity analyses do not establish a general molecular advantage. The graph reduced average landmark error without a comparably large expression benefit.

[Per-gene results](genes.csv) · [Landmark residuals](landmarks.csv) · [Omitted-fiducial sensitivity](sensitivity.csv) · [Donor summaries](report.json) · [D2 example](D2-IGKC.csv)

## 2. A molecular compass for unknown orientations

The ±45° restriction is inappropriate when mounting angles are unknown. We therefore tested an alternative developed **on this cohort**. For each of the 32 non-target features, take its standardized regional signal and compute the mass-weighted spatial first moment relative to the tissue center, divided by RMS tissue radius. The features here are square roots of within-region normalized gene profiles. If `u_g` is the moving direction and `v_g` is its reference counterpart, the initial rotation is

`atan2(Σ cross(u_g, v_g), Σ dot(u_g, v_g))`.

The resultant relative to the sum of the products of lengths measures directional agreement, not probability of success. Initialize Huber expression OT at offsets −30°, −15°, 0°, 15° and 30° from this angle. Reject fits pointing more than a quarter-turn away and select the largest retained mass. The first moment alone can be imprecise; the search is intended to prevent gross failures. [Algorithm](compass.mjs)

**Stress test.** Rotate the later plane and its fiducials around its centroid through 0°, 30°, …, 330°, holding the partition fixed. Compare the fitted angle to the H&E rigid transform. The 10° and 90° thresholds are descriptive engineering cutoffs. Gap and adjacent pairs are from the same eight tumors. Repeated rotations test coordinate dependence, not independent samples. All models in this sweep returned fits.

| Method | Gap trials ≤10° | Adjacent trials ≤10° | Errors >90° across both |
|---|---:|---:|---:|
| Geometry OT | 194/240 | 291/336 | 58 |
| Geometry constrained to ±45° | 56/240 | 78/336 | 294 |
| Expression OT | 218/240 | 314/336 | 13 |
| Five uniform expression starts | 119/240 | 176/336 | 120 |
| Five starts around a shuffled compass | 180/240 | 180/336 | 192 |
| Compass alone | 132/240 | 192/336 | 0 |
| Compass + five local starts | 240/240 | 336/336 | 0 |

The compass rotates with its input by construction, so the important observation is that all **48 underlying pairs** were within 10°, not that there were 576 independent successes. On gap pairs it had **worse median angle error** than ordinary expression OT (1.86° vs 1.47°). All nine gap reversals of ordinary expression OT came from one pair, D4/D6. At an imposed 180° rotation the ordinary fit missed by 179.99° and the guided fit by 1.24°. A shuffled control permutes feature identity only for the initial compass; refinement still uses correct feature identities. On the original, mostly upright inputs, the compass did **not** improve held-out gene prediction (0.2810 vs 0.2817). Its potential value is avoiding large errors under unknown orientation.

**Falsification by cropping.** Drop the outermost 10%, 20% or 35% of spots from each of four edges separately, re-partition the retained points, and rotate by 137°. Score all original fiducials, including any outside retained tissue. The guided fit stayed within 10° on **76/80, 65/80 and 40/80** trials respectively. At 35% loss it reversed twice, including F3→F1 cropped from the bottom (118.27° error). A five-uniform-start control scored 64, 62 and 32 of 80; at this single test angle one uniform start is close to the inverse rotation. The compass is **not** invariant to missing tissue. Its coherence should not be sold as confidence.

[Gap rotations](rotations.csv) · [Adjacent rotations](adjacent-rotations.csv) · [Crop tests](crops.csv) · [Live replay](http://127.0.0.1:7146/#rotation)

### 2b. Can local votes survive a missing edge?

After the compass failed on the F and A crops, we developed a second global rigid estimator. Instead of assuming corresponding tissue centroids, [each regional pair votes for a translation](votes.mjs) at every candidate angle. Standardize each matching profile feature over regions within its plane and normalize the resulting regional vectors to unit length. The weight for a pair is the product of regional masses times `0.35 + cosine similarity`. Dissimilar regions can vote against a pose. The **shape-only control** uses the same search with similarity weight fixed to one.

At 10° increments, place these votes on a 43 × 43 displacement grid in units of the reference RMS radius, with step 0.075 and Gaussian bandwidth 0.19. Start from the largest peak within one radius and a rival separated by over 60°. Refine both by local translation and angular search with a continuous Gaussian score. The Explorer attaches unbalanced transport links **after** this pose is fixed; those links do not generate the pose. The comparison map measures sensitivity to removing expression from the votes. This is an adaptation of the [generalized Hough idea](https://www.cs.utexas.edu/~dana/HoughT.pdf), not a claim of methodological priority.

**Revisiting the development cases.** Across the same 80 gap-pair perturbations per severity, expression voting passed the 10° check on 79, 78 and 78 trials at 10%, 20% and 35% loss respectively, compared with 76, 65 and 40 for the compass. On the F3 bottom crop, the original 118.27° compass error fell to 5.07°, but landmark RMSE was still 543 µm. These are development-set results. [Axis-aligned tests](votes.csv)

**Changed stress test.** Use the 28 adjacent pairs instead. For each pair cut away the lowest 35% of projections along each of 45°, 135°, 225° and 315° separately. Rebuild neighborhoods and apply a seeded continuous random rotation. All methods see the same 112 inputs. For a negative control, shuffle entire regional expression profiles on the moving plane without changing spot coordinates, masses or ground truth. This destroys the spatial association while retaining the profile vectors.

| Rigid estimator | ≤10° | >90° | Mean landmark RMSE, µm | Excluded-gene r | Excluded-gene MAE |
|---|---:|---:|---:|---:|---:|
| Compass + OT | 46/112 | 2 | 995 | 0.123 | 0.635 |
| Shape votes | 28/112 | 59 | 2,712 | 0.030 | 0.666 |
| Shuffled regional profiles | 19/112 | 59 | 2,752 | 0.025 | 0.670 |
| Local molecular votes | **107/112** | **0** | **285** | **0.215** | **0.603** |

The first two columns count perturbations. The final three weight each donor equally. **Molecular validation did not use any H&E marks**: at every retained moving spot, map its location by the estimated transform and predict the excluded genes by a 200 µm Gaussian kernel on the intact reference. Compare to the actual retained measurements. Exclude undefined correlations (one crop had 11 rather than 12 informative genes for every method); include all genes in MAE. This one-neighbor transfer task differs from the earlier two-neighbor interpolation experiment. Local voting improved mean r over the compass in each of eight tumors; the donor-averaged difference was +0.0925 (paired donor bootstrap 2.5th–97.5th percentiles +0.064 to +0.122). Five angle errors over 10° remained, all in A and B. Predictive correlations are still modest.

The crop geometry, poses and pairs changed, but **the donors did not**. This is a stress test without external replication. The algorithm was developed after seeing some failures, sample size is small, gene patterns may be correlated, and cropping a coordinate list does not reproduce real damage, distortion or section-specific dropout. The intervals summarize sensitivity to donor resampling only. [Diagonal trial rows](oblique.csv) · [Generator](oblique-run.mjs) · [Independent R aggregation](brief.R)

### 2c. External check on a different assay and tissue

We froze the registration code, then evaluated a separate cohort from [Maynard et al., Nature Neuroscience (2021)](https://doi.org/10.1038/s41593-020-00787-0), using the [spatialLIBD release](https://research.libd.org/spatialLIBD/) and the [HumanPilot source tree](https://github.com/LieberInstitute/HumanPilot/tree/044446d6bd8fc154aa74f7be62ec67effb1ec376). This checks whether the **registration principle** transfers to 10x Visium cortex. It does not replicate the tumor biology or evaluate real tears.

The 12 sections comprise two pairs of directly adjacent 10 µm sections per donor (three donors). Pair starts are 151507, 151509, 151669, 151671, 151673 and 151675, each paired with its numeric successor. No fit bridges the much larger separation between pairs. Corrected for hexagonal array geometry, coordinates are `(50 × array_col, 50√3 × array_row)` in µm. We used a new fixed cortex-specific panel of 32 matching and 12 excluded genes [listed here](cortex.py). The kernel, region cap, vote parameters and compass remained unchanged. Thus this is a transfer test of the algorithm with **tissue-specific features**, not of a frozen tumor panel.

Each pair was run intact with no added rotation, then under four 35% diagonal cuts and seeded random rotations. Held-out r and MAE use the same direct gene-transfer evaluation as §2b. For each labelled moving spot, record whether the nearest reference spot within 200 µm carries the same layer annotation. Missing neighbors or missing reference labels count as misses. Agreement is not chance-corrected and may be high in broad layers. Methods are paired within each perturbation. With identical numbers of perturbations per donor, averaging trials weights all three donors equally.

| Method | Intact r | Intact agreement | Cropped r | Cropped agreement |
|---|---:|---:|---:|---:|
| Compass | 0.275 | 86.1% | 0.195 | 60.1% |
| Geometry votes | 0.275 | 84.7% | 0.057 | 37.9% |
| Shuffled profiles | 0.011 | 29.4% | 0.031 | 27.5% |
| Local molecular votes | **0.277** | **87.6%** | **0.240** | **80.8%** |

The intact molecular advantage was very small. After cropping, molecular votes beat the compass for both endpoints in all 24 paired perturbations, **not 24 independent donors**. The direction was consistent in all three donors. There was no independent landmark reference in this cohort, so no absolute angular accuracy is claimed.

**Annotation audit:** some first-round annotation CSVs include other samples and barcodes recur between slides. An initial barcode-only join disagreed with published totals and was discarded. The corrected join uses slide ID plus barcode, matching the authors' 47,681 spots and 47,329 assigned labels. The [original layer assignment](https://pmc.ncbi.nlm.nih.gov/articles/PMC8095368/#S14) used cytoarchitecture, dimensionality reduction, MBP and PCP4; it is not independent histology-only truth. Repeating the entire comparison without MBP or PCP4 in the features, endpoints or depth denominator gave **81.2% vs 60.3%** cropped agreement and **r = 0.230 vs 0.192** for molecular votes versus compass. Other molecular correlations may remain.

[Input URLs and hashes](cortex-inputs.csv) · [Primary trials](cortex.csv) · [Redacted sensitivity analysis](cortex-redacted.csv) · [Frozen algorithm hashes and summaries](cortex.json) · [Runner](cortex-run.mjs)

## 3. Forecast error before revealing expression

Keep the molecular predictor fixed. Rank locations separately for each hidden gene and section using only visible measurements, fitted transforms and query coordinates. Retain the lowest-risk fraction; ties at the cutoff receive fractional weights. The rigid/smooth statistic compares transformed positions of the same right-plane probe. Local variation is the square root of the mean of the two Gaussian-weighted **within-plane** variances, not the difference between the flank means. [Code](risk.mjs)

| Selection rule | MAE at 25% | MAE at 50% | MAE at 75% | Tumors improving at 50% |
|---|---:|---:|---:|---:|
| Low rigid/smooth displacement | 0.586 | 0.583 | 0.580 | 2/8 |
| Low rigid/smooth prediction gap | 0.541 | 0.550 | 0.561 | 8/8 |
| Low flank disagreement | 0.521 | 0.533 | 0.548 | 8/8 |
| Low within-plane variation | 0.428 | 0.474 | 0.521 | 8/8 |
| Low predicted expression | 0.582 | 0.578 | 0.578 | 4/8 |
| Nearby measured spots | 0.559 | 0.565 | 0.568 | 6/8 |

All locations: **0.576**. Keeping half by variation within each decile of predicted expression gave **0.529**. Thus simply selecting low-expression neighborhoods does not explain the entire result. This is **selective error**: no prediction changed, only the locations included. The same data were used to explore multiple signals. These ranks are not calibrated intervals, and local variation includes biological heterogeneity and technical count noise.

[Full selective errors](risk.csv) · [Case summaries](risk.json) · [Risk maps](http://127.0.0.1:7146/#risk)

## 4. What gets filtered out?

To assess the consequence for annotated tissue, use the **single closest neighbor** of the pathologist-labelled plane in each tumor to predict its 12 evaluation genes. Condition on H&E placement as before. This differs from the two-flank experiment: seven annotated planes are endpoints. Retain half each gene's spots by neighboring within-plane variation. Measure error over all selected locations; evaluate coverage only where determinate annotations exist. A transition means any differently labelled determinate spot within 300 µm. It is not necessarily a tumor margin.

| Policy | MAE | Transition retained | Interior retained |
|---|---:|---:|---:|
| No filtering | 0.608 | 100% | 100% |
| Global low variation | 0.504 | 45.9% | 53.7% |
| Within 400 µm tiles | 0.583 | 47.8% | 51.1% |
| Within 600 µm tiles | 0.573 | 47.1% | 51.5% |
| Within tissue-contrast strata | 0.518 | 48.2% | 52.3% |

For tiled quotas, average inclusion weights over four half-tile offsets. For contrast strata, compute a neighboring multigene score from the other tumors' invasive-region annotations as below, divide probes into deciles of its local variation, and select within each decile. No target-plane labels are used to allocate the quota. The average coverage gap narrowed, but individual series varied: in C, global filtering retained only 26.4% of transitions versus 57.0% of interiors. The policy comparisons were post hoc. [All policies](boundary.csv)

**Independent tissue endpoint.** Use the study pathologist's labels, not gene-derived clusters. For each endpoint, require at least 10 positive and 10 determinate negative spots per donor for training and aggregation. On each training donor, standardize all 44 genes within the labelled plane and subtract the negative-region average vector from the positive-region average vector. Average the contrasts over eligible *other* donors. Apply that vector to standardized expression on the nearest neighboring plane of the test tumor and spatially smooth the score. This is a different task from the 12-gene holdout. Neither the test donor's labels nor target expression inform the neighbor score. Same-plane expression is shown separately as a reference. G2 has equidistant G1 and G3, with G1 used as the nearest and G3 as the farthest comparison.

| Endpoint | Eligible tumors | Neighbor panel AUROC / AP | Single gene AUROC / AP | Rotated AUROC / AP |
|---|---:|---:|---:|---:|
| Invasive cancer vs other determinate labels | 8 | 0.828 / 0.794 | ERBB2: 0.852 / 0.838 | 0.413 / 0.524 |
| Immune infiltrate vs other determinate labels | 4 (E–H) | 0.907 / 0.658 | IGKC: 0.683 / 0.259 | 0.443 / 0.106 |

AUROC ranks a positive against a negative; average precision (AP) accounts for precision at score thresholds. Mean positive fractions were 55.0% and 11.4%, respectively. These are macro averages. The candidate gene panel was selected for this study and the sample is small. High neighbor agreement may reflect broad spatial compartments: the most distant available plane also had strong ranking performance. On H1, IGKC alone ranked poorly (AUROC 0.277), while the panel trained on E–G ranked well (0.983). This is an illustrative extreme, not an independent validation of an immune-cell detector. The maps distinguish determinate labels from unlabelled areas. In the interface, the third map filters the **contrast score**; the policy table separately filters **each gene**.

[Pathology metrics](pathology.csv) · [Immune score probes](immune-spots.csv) · [Interactive comparison](http://127.0.0.1:7146/#labels)

## 5. Does a path imply a 3D boundary?

We tested a weaker, falsifiable condition: **does the measured order support a stronger through-plane path than alternative orders?** Within each section, rank IGKC and KRT19 with midranks, assigning zeros rank zero. An eligible location has positive IGKC and a neighbor within 300 µm on the other side of the KRT19 75th percentile. Regions of varying KRT19 are a marker-defined proxy only. A path selects one eligible measured spot per section. Every adjacent link must lie within the chosen in-plane radius under *both* constrained geometry and molecular fits.

Compute all unordered pair fits before testing orders. Use a layered widest-path dynamic program to maximize the minimum IGKC rank along a path. Enumerate all orders up to reversal, including the recorded one. At 200 µm, the counts of equally strong or stronger paths were **A 344/360, B 333/360, C 123/360, D 137/360**. The three-plane series have only three distinct orders. Sensitivity to 150–300 µm is visible in [continuity.csv](continuity.csv).

This is a descriptive reorder control, not a calibrated permutation p-value: inter-plane separation and tissue similarity vary, and orders are not biologically exchangeable. The result does not rule out continuity. It shows why an attractive chain of high-expression spots is inadequate evidence for an order-specific, closed immune-cell surface. There are no one-to-one cell claims. [Inspect the paths](http://127.0.0.1:7146/#paths)

## Research lineage

The following are sources of ideas and data, not published results for this implementation. Open-access literature was searched through Europe PMC.

- [Andersson et al., HER2-positive spatial deconvolution](https://europepmc.org/articles/PMC8516894): original data, H&E, acquisition geometry and regional annotations.
- [Liu, Zeira & Raphael, PASTE2](https://europepmc.org/articles/PMC10538490): partial overlap. Here KL-relaxed transport replaces partial fused Gromov–Wasserstein; no PASTE2 implementation or head-to-head comparison is claimed.
- [Xia et al., ST-GEARS](https://europepmc.org/articles/PMC11379900): rigid placement followed by local correction. The present smooth model is a simpler residual field.
- [Clifton et al., STalign](https://europepmc.org/articles/PMC10709594): independent structural points and expression checks. Our field is not diffeomorphic.
- [Jones et al., GPSA](https://europepmc.org/articles/PMC10482692): evaluate predictions on unseen readouts. We remove an interior molecular plane rather than sampling held-out spots.
- [Carlone, Calafiore & Dellaert, pose graph optimization](https://dellaert.github.io/files/Carlone16tro.pdf): reconciling noisy relative poses across a graph. Our alternating update has no global optimality certificate.
- [Reddy & Chatterji, rotation/scale registration](https://doi.org/10.1109/83.506761) and [Kabsch, weighted vector alignment](https://doi.org/10.1107/S0567739476001873): orientation ambiguity and vector-based rotation. The molecular moment construction and local search are exploratory adaptations.
- [Shah et al., selective regression](https://proceedings.mlr.press/v162/shah22a/shah22a.pdf): coverage, error and subgroup tradeoffs. We check tissue interfaces rather than demographic groups.
- [Vipond et al., spatial patterns of tumor immune cells](https://europepmc.org/articles/PMC8522280): sensitivity to scale when studying spatial organization. [Pollack, maximum capacity routes](https://doi.org/10.1287/opre.8.5.733): the bottleneck objective. The path analysis is not a persistent homology calculation.

## Reproduction

The checked-in `series/*.json` files suffice for the analyses. From `tissue-atlas/research/`, using a recent Node.js, Python 3 for the converter test, and optional base R for the illustrated brief:

```sh
node run.mjs
node rotation-run.mjs
node crop-run.mjs
node vote-run.mjs
node oblique-run.mjs
node risk-run.mjs
node pathology-run.mjs
node figure-data.mjs
node --test ../atlas.test.mjs research.test.mjs
Rscript --vanilla brief.R
```

The scripts overwrite their corresponding derived CSV/JSON outputs. The R script independently aggregates the exported rows and checks key values before rendering the study-specific PDF. To rebuild the panel itself on macOS with Python 3.11+, download `count-matrices.zip`, `spot-selections.zip`, `images.zip` and `meta.zip` from the [release](https://zenodo.org/records/4751624) into a dedicated scratch directory, then run `python3 her2.py /path/to/scratch`. The script verifies archive checksums, uses `bsdtar` with the authors' published extraction instructions, and uses `sips` for the images. It writes the new derivative into `series/`. Raw archives are not included in the project.

To regenerate the separate cortex check from the public HDF5 and annotation files, use a new external scratch directory, `curl`, Python 3.11+ with `h5py` and NumPy, and Node. Only derived scores and input provenance are included for this cohort. The downloader reuses cached files and retries transient failures.

```sh
uv run --no-project --with h5py python cortex.py /path/to/cortex-scratch
node cortex-run.mjs /path/to/cortex-scratch
node cortex-run.mjs /path/to/cortex-scratch --redact
```

**Next confirmation:** freeze the panels, angle starts, crop severities, support thresholds, coverage rules and endpoints. Evaluate on additional independently acquired serial tumors with blinded, repeated fiducial placement and more than one annotated plane per donor. Include unknown mounting orientations, independently assessed missing areas, assay-depth controls and immune-specific measurements. A high-resolution Xenium stack is a different measurement regime; the spot-scale kernels and radii here must not be assumed appropriate there.
