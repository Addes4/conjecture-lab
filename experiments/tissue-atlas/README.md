# Registration of serial tissue sections

How reliably can neighboring tissue sections be aligned after some tissue is lost? The HER2ST study compares shape and molecular measurements across 36 sections from eight tumors. The [research report](research/REPORT.md) documents the study design, negative results, landmark limitations, external cortex comparison and data sources.

[Illustrated research brief](research/Tissue-Atlas.pdf) · [Reproduction instructions](research/REPORT.md#reproduction) · [All held-out sections](research/footprints.csv)

## Input data

The released [section series](research/series/) contain the observations used in the HER2ST analyses. The [validator](data.mjs) accepts the following data structure.

- `name`, `genes` (ordered, distinct names), `heldOut` (optional subset excluded from matching), `sections` (array in acquisition order).
- Each section: unique string `id`, strictly increasing `z` in µm, `cells` array. Use measured distances, including gaps. Coordinates must share axis orientation and units.
- Each cell or spot: finite `x`, `y` in µm, `expression` (nonnegative numbers in gene order), optional string `id`, `type`, and positive `weight` (default 1). Missing types are unannotated. Geometry-only inputs can use `genes: []` and `expression: []`.
- Optional section `landmarks`: array of `{ "id": "L1", "x": 125, "y": 240 }` entries in native coordinates. Use the same ID for the same independently annotated structure across sections.
- Optional section `image`: `{ "src": "data:image/png;base64,…", "x": 0, "y": 0, "width": 1200, "height": 900 }`. Use an embedded PNG or JPEG with image origin and extents in µm, x right and y down.

The input format supports 2–32 sections, at least eight cells and three distinct locations per section, 150,000 observations total, 128 genes and 64 populations. Select a common field of view and a gene panel for large studies.

### Convert Xenium exports

`xenium.py` reads `cells.csv` and `cell_feature_matrix/{barcodes.tsv,features.tsv,matrix.mtx}` (plain or gzip). It joins by cell barcode, selects genes by the second feature column, and streams the sparse integer counts. Create a manifest outside the repository, replacing the example paths, panel and coordinates with those for your dataset:

```json
{
  "name": "Paired sections",
  "genes": ["EPCAM", "COL1A1", "CD3D", "KRT19"],
  "heldOut": ["KRT19"],
  "sections": [
    {
      "id": "S01",
      "z": 0,
      "folder": "section-01",
      "bounds": [100, 50, 1600, 1550],
      "annotations": "section-01/types.csv",
      "landmarks": [{"id": "L1", "x": 470, "y": 300}]
    },
    {
      "id": "S02",
      "z": 20,
      "folder": "section-02",
      "bounds": [100, 50, 1600, 1550],
      "landmarks": [{"id": "L1", "x": 481, "y": 291}]
    }
  ]
}
```

Paths are relative to the manifest. `bounds` is optional `[xmin, ymin, xmax, ymax]` in µm. Optional `annotations` is a CSV with `cell_id,type` headers. For an optional `image`, substitute `path` to a local file for `src` in the image schema above.

```sh
python3 experiments/tissue-atlas/xenium.py /path/to/manifest.json /path/to/atlas.json
```

The converter creates a new file and will not overwrite an existing one.

## Registration and evaluation

1. Partition each section into up to 80 spatial neighborhoods using farthest-point seeds and three weighted centroid updates. Each has a fraction of the section mass, a mean expression vector and a type histogram.
2. Initialize each later plane relative to its immediate predecessor using weighted centers and, by default, principal axes. A 180° alternative handles axis ambiguity. The spatial cost is squared distance in units of 0.31 times the target RMS radius. The optional costs are squared Hellinger distances between normalized profiles, weighted 4 for expression and 3 for types. Empty profiles contribute no cost.
3. Alternate KL-relaxed Sinkhorn transport (20 scaling iterations, marginal penalty 0.95, entropy annealed from 0.48 to 0.135) and weighted rigid fitting to transported region barycenters. Weak destination marginals below 25% of their input mass are excluded. Links below 0.1% of the source mass are pruned; rows below 25% retained mass are unmatched. These are heuristic thresholds, not calibrated evidence levels.
4. Compare least squares, Huber reweighting and deterministic two-region RANSAC. After ten rigid updates, smooth mode adds four updates with Gaussian-smoothed residual displacements shrunk toward zero by the selected penalty. This does not guarantee invertibility. The stack composes adjacent transforms, so drift can accumulate. Failed pairs are flagged and excluded from interpolation and benchmark errors.

The [synthetic benchmark](benchmark.mjs) tests a 17° rotation and translation on a selected section, optionally removing an edge, cutting a tear, reflecting a peripheral fold or applying a sinusoidal displacement. The score uses all retained original coordinates, including unmatched regions. **Consecutive sections** instead uses shared landmark IDs and the held-out genes. Both modes compare estimators and rigid versus smooth fits across the available feature combinations.

Position RMSE pools observations or landmarks across successful pairs. Source and target coverage count regions with retained transport links, including failed pairs in the denominators. Held-out Pearson correlations compare source regional means with transport-weighted target predictions, pooled across linked regions and averaged over evaluable genes. Missing landmarks or uninformative held-out genes yield no corresponding score. Use independently chosen annotations and held-out genes to avoid indirect leakage. Synthetic results do not establish performance on real tissue.

## Checks

With recent Node.js and Python 3:

```sh
node --test experiments/tissue-atlas/atlas.test.mjs experiments/tissue-atlas/research/research.test.mjs
```

The tests cover rigid recovery, missing tissue, soft correspondence, held-out leakage, smooth deformation, input validation, conversion of a generated Xenium-format fixture, reproducible real-data failures, rotation equivariance, path enumeration, and donor isolation. See [the reproduction protocol](research/REPORT.md#reproduction) to rerun the studies.
