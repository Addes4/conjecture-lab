import {transform} from "../registration.mjs";
import {quota} from "./risk.mjs";
import {sample, mean, scoringFrame} from "./study.mjs";

// Keep the same fraction of low- and high-contrast neighborhoods, using
// a source-plane tissue contrast learned from other donors only.
function stratifiedQuota(rows, bins) {
  const weights = new Float64Array(rows.length);
  const sorted = rows.map((_, i) => i).sort((a, b) => rows[a].context - rows[b].context);
  for (let k = 0; k < bins; k++) {
    const indices = sorted.slice(Math.floor(k * rows.length / bins), Math.floor((k + 1) * rows.length / bins));
    const local = quota(indices.map(i => rows[i]), "spread", 0.5);
    indices.forEach((index, i) => { weights[index] = local[i]; });
  }
  return weights;
}

// The allocation sees all query coordinates, including unlabelled ones.
// Labels enter only when measuring which types of location were retained.
export function boundaryAudit(study, annotations, tileSizes, context) {
  const {nodes, data} = study;
  const target = nodes.find(node => node.section.id === annotations.section);
  const source = nodes.find(node => node.section.id === annotations.near);
  const expression = data.heldOut.map(gene => data.genes.indexOf(gene));
  const frame = scoringFrame(target, source);
  const field = source.section.cells.map(spot => ({
    x: spot.x, y: spot.y, values: expression.map(g => spot.expression[g])
  }));
  const forecasts = target.section.cells.map(spot => sample(field, transform(frame, spot), true));
  const labels = new Map(annotations.rows.map(row => [row.id, row.transition]));
  const results = [];
  for (const [g, gene] of data.heldOut.entries()) {
    const rows = target.section.cells.map((spot, i) => ({
      id: spot.id, x: spot.x, y: spot.y, spread: forecasts[i].variances[g],
      context: context[i],
      error: Math.abs(forecasts[i].values[g] - spot.expression[expression[g]])
    }));
    for (const tile of tileSizes) {
      const coverage = tile === null ? 1 : 0.5;
      let weights;
      if (tile === "contrast") weights = stratifiedQuota(rows, 10);
      else weights = quota(rows, "spread", coverage, tile);
      const boundary = [];
      const interior = [];
      const weightedErrors = [];
      rows.forEach((row, i) => {
        weightedErrors.push(row.error * weights[i]);
        if (!labels.has(row.id)) return;
        if (labels.get(row.id)) boundary.push(weights[i]);
        else interior.push(weights[i]);
      });
      results.push({
        gene, tile, mae: mean(weightedErrors) / coverage,
        boundary: mean(boundary), interior: mean(interior)
      });
    }
  }
  return results;
}
