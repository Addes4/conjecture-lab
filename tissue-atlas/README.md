# Tissue Atlas

An in-browser registration workbench for consecutive spatial transcriptomics sections. No package installation, backend or cloud account is needed.

From the repository root:

```sh
python3 -m http.server 7146 --bind 127.0.0.1 --directory tissue-atlas
```

Open [127.0.0.1:7146](http://127.0.0.1:7146/). The Explorer starts with a deterministic eight-section **synthetic** example. User imports are read locally in the tab and reset on reload. Keep private experiment files outside the served directory.

## Real data: HER2 study

Start with the [seven-page illustrated brief](research/Tissue-Atlas.pdf) or the [research report and sources](research/REPORT.md). The browser includes the analysis panel, spot coordinates, available pathology labels and resized H&E images from 36 sections of eight tumors. These are multi-cell spatial transcriptomics spots, not Xenium cells. Source: [Alma Andersson, Zenodo 4751624](https://doi.org/10.5281/zenodo.4751624), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

- [Rotation lab](http://127.0.0.1:7146/#rotation) opens on a half-turn failure. Try [F3 tissue loss](http://127.0.0.1:7146/#loss) to see why local molecular votes helped when a large piece was missing. The results include a [separate Visium cortex check](research/cortex.csv). For new inputs with non-held-out genes, select **Regional votes · Rigid** under Registration, or choose the molecular compass via **Registration settings → Initialization**.
- [Missing section](http://127.0.0.1:7146/#study) compares predicted with measured expression. Switch tumor D, plane D2 between geometry, constrained geometry and expression OT. Move the divider across the map.
- [Error forecast](http://127.0.0.1:7146/#risk) tests where different uncertainty measures select lower-error spots.
- [Tissue labels](http://127.0.0.1:7146/#labels) examines the study pathologist's labels against scores from neighboring planes. Try tumor H and the immune-infiltrate endpoint.
- [3D paths](http://127.0.0.1:7146/#paths) challenges an apparent marker chain by changing link radius and section order. **Trace in 3D** opens the measured spots; the dashed line represents a proposed path.

**Open series in 3D** uses the full observed stack, not a gap-test fit. Select a plane and turn on **Histology underlay**. The bundled HER2 study has no per-cell labels; open a region's observations to see pathology where available. The **Benchmark** tab is a separate interactive pairwise experiment on the dataset currently in the Explorer.

## Explore

- Drag to orbit, Shift-drag to pan, scroll to zoom. Choose a thumbnail or use the arrow keys for individual sections. **Show all** restores the stack. Section spacing multiplies the physical z distance for display; 1× is unexaggerated. The scale bar measures the horizontal direction.
- Toggle populations or Shift-click one to isolate it. **Gene expression** uses a log(1 + value) scale shared by all sections. Filters affect display only.
- Click a point to inspect its region, original observations and ranked links to adjacent sections. Percentages are fractions of the selected region's incident transport mass, not probabilities of cell identity. Selecting a link opens the supporting section.
- **Sections** shows the measured planes in the registered coordinate frame. **Volume** adds four intermediate planes per successful pair. It samples transport links and shifts observed source neighborhoods toward linked target centers, preserving offsets from their centers. Colors refer to the source measurements. These extra points are illustrative interpolations; picking always uses measured points.
- The registration menu changes the estimator and transform. The gear controls matching features, initialization and deformation penalty. **Show uncertainty** maps the distance in µm between rigid and smooth placements of each region center after composing transformations to the first section. It measures model sensitivity, not statistical confidence. Both fits can be wrong. The first section is fixed.
- **Export** saves the canvas, input JSON, or a registration JSON containing options, transforms, alternative fits, regional links, region membership and registered coordinates. Section and region indices in JSON are zero-based. The inspector displays one-based region numbers. `registeredCells` follows source cell order.

## Load measurements

Use **Import → Download example JSON** for a small, complete example. For generic data, supply:

- `name`, `genes` (ordered, distinct names), `heldOut` (optional subset excluded from matching), `sections` (array in acquisition order).
- Each section: unique string `id`, strictly increasing `z` in µm, `cells` array. Use measured distances, including gaps. Coordinates must share axis orientation and units.
- Each cell or spot: finite `x`, `y` in µm, `expression` (nonnegative numbers in gene order), optional string `id`, `type`, and positive `weight` (default 1). Missing types are unannotated. Geometry-only inputs can use `genes: []` and `expression: []`.
- Optional section `landmarks`: array of `{ "id": "L1", "x": 125, "y": 240 }` entries in native coordinates. Use the same ID for the same independently annotated structure across sections.
- Optional section `image`: `{ "src": "data:image/png;base64,…", "x": 0, "y": 0, "width": 1200, "height": 900 }`. Use an embedded PNG or JPEG with image origin and extents in µm, x right and y down. The underlay is available with rigid transforms only.

Browser limits: 64 MiB JSON, 2–32 sections, at least eight cells and three distinct locations per section, 150,000 observations total, 128 genes and 64 populations. Select a common field of view and a gene panel for large studies.

### Convert Xenium exports

`xenium.py` reads `cells.csv` and `cell_feature_matrix/{barcodes.tsv,features.tsv,matrix.mtx}` (plain or gzip). It joins by cell barcode, selects genes by the second feature column, and streams the sparse integer counts. Create a manifest outside the served folder, replacing the example paths, panel and coordinates with those for your dataset:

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
python3 tissue-atlas/xenium.py /path/to/manifest.json /path/to/atlas.json
```

Choose **Import** and select `atlas.json`. The converter creates a new file and will not overwrite an existing one.

## Registration and evaluation

1. Partition each section into up to 80 spatial neighborhoods using farthest-point seeds and three weighted centroid updates. Each has a fraction of the section mass, a mean expression vector and a type histogram.
2. Initialize each later plane relative to its immediate predecessor using weighted centers and, by default, principal axes. A 180° alternative handles axis ambiguity. The spatial cost is squared distance in units of 0.31 times the target RMS radius. The optional costs are squared Hellinger distances between normalized profiles, weighted 4 for expression and 3 for types. Empty profiles contribute no cost.
3. Alternate KL-relaxed Sinkhorn transport (20 scaling iterations, marginal penalty 0.95, entropy annealed from 0.48 to 0.135) and weighted rigid fitting to transported region barycenters. Weak destination marginals below 25% of their input mass are excluded. Links below 0.1% of the source mass are pruned; rows below 25% retained mass are unmatched. These are heuristic thresholds, not calibrated evidence levels.
4. Compare least squares, Huber reweighting and deterministic two-region RANSAC. After ten rigid updates, smooth mode adds four updates with Gaussian-smoothed residual displacements shrunk toward zero by the selected penalty. This does not guarantee invertibility. The stack composes adjacent transforms, so drift can accumulate. Failed pairs are flagged and excluded from interpolation and benchmark errors.

**Benchmark → Known transformation** tests a 17° rotation and translation on a selected section, optionally removing an edge, cutting a tear, reflecting a peripheral fold or applying a sinusoidal displacement. The score uses all retained original coordinates, including unmatched regions. **Consecutive sections** instead uses shared landmark IDs and the held-out genes. Both modes compare estimators and rigid versus smooth fits across the available feature combinations. Download the table as CSV.

Position RMSE pools observations or landmarks across successful pairs. Source and target coverage count regions with retained transport links, including failed pairs in the denominators. Held-out Pearson correlations compare source regional means with transport-weighted target predictions, pooled across linked regions and averaged over evaluable genes. Missing landmarks or uninformative held-out genes yield no corresponding score. Use independently chosen annotations and held-out genes to avoid indirect leakage. Synthetic results do not establish performance on real tissue.

## Checks

With recent Node.js and Python 3:

```sh
node --test tissue-atlas/atlas.test.mjs tissue-atlas/research/research.test.mjs
```

The tests cover rigid recovery, missing tissue, soft correspondence, held-out leakage, smooth deformation, input validation, conversion of a generated Xenium-format fixture, reproducible real-data failures, rotation equivariance, path enumeration, and donor isolation. See [the reproduction protocol](research/REPORT.md#reproduction) to rerun the studies.
