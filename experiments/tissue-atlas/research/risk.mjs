import {distance, transform} from "../registration.mjs";
import {inverse} from "./poses.mjs";
import {mean, sample} from "./study.mjs";

export const signals = {
  pose: "Rigid/smooth displacement",
  shift: "Rigid/smooth expression gap",
  flanks: "Neighbor disagreement",
  spread: "Within-plane variation",
  level: "Predicted expression",
  offset: "Nearest spot distance"
};

// These six diagnostics are observable before the hidden counts are opened.
export function diagnostics(fit, probe) {
  const left = sample(fit.left, probe, true);
  const right = sample(fit.fields.molecular, probe, true);
  const smooth = sample(fit.fields.smooth, probe);
  const source = transform(inverse(fit.fits.molecular), probe);
  const pose = distance(transform(fit.fits.smooth, source), probe);
  const offset = Math.max(left.nearest, right.nearest);
  return left.values.map((value, g) => ({
    pose, offset,
    shift: Math.abs(smooth.values[g] - right.values[g]) / 2,
    flanks: Math.abs(value - right.values[g]),
    spread: Math.sqrt((left.variances[g] + right.variances[g]) / 2),
    level: (value + right.values[g]) / 2
  }));
}

// Fractional inclusion at a tied cutoff avoids giving a deterministic
// spatial ordering an unfair advantage (e.g., many identical zero counts).
function assignQuota(rows, indices, key, coverage, weights, share) {
  const sorted = [...indices].sort((a, b) => rows[a][key] - rows[b][key]);
  const count = sorted.length * coverage;
  let start = 0;
  while (start < count) {
    let end = start + 1;
    while (end < sorted.length && rows[sorted[end]][key] === rows[sorted[start]][key]) end++;
    const weight = share * Math.min(1, (count - start) / (end - start));
    for (let i = start; i < end; i++) weights[sorted[i]] += weight;
    start = end;
  }
}

// Average four tile origins to reduce sensitivity to a single arbitrary
// grid alignment. These are inclusion weights, not confidence probabilities.
export function quota(rows, key, coverage, tile = 0) {
  const weights = new Float64Array(rows.length);
  if (!tile) {
    assignQuota(rows, rows.map((_, i) => i), key, coverage, weights, 1);
    return weights;
  }
  for (const dx of [0, tile / 2]) {
    for (const dy of [0, tile / 2]) {
      const blocks = new Map();
      rows.forEach(({x, y}, i) => {
        const block = `${Math.floor((x + dx) / tile)},${Math.floor((y + dy) / tile)}`;
        if (!blocks.has(block)) blocks.set(block, []);
        blocks.get(block).push(i);
      });
      for (const indices of blocks.values()) assignQuota(rows, indices, key, coverage, weights, 0.25);
    }
  }
  return weights;
}

export function retainedError(rows, key, coverage, tile = 0) {
  const weights = quota(rows, key, coverage, tile);
  const sum = rows.reduce((total, row, i) => total + row.error * weights[i], 0);
  return sum / (rows.length * coverage);
}

function compareAtSimilarLevels(rows, key) {
  const byExpression = [...rows].sort((a, b) => a.level - b.level);
  const values = [];
  for (let i = 0; i < 10; i++) {
    const bin = byExpression.slice(Math.floor(i * rows.length / 10), Math.floor((i + 1) * rows.length / 10));
    values.push(retainedError(bin, key, 0.5));
  }
  return mean(values);
}

export function riskExperiment(experiment, genes) {
  const {records, frame, fit} = experiment;
  const diagnosticsBySpot = records.map(row => diagnostics(fit, transform(frame, row.spot)));
  return genes.map((gene, g) => {
    const rows = records.map(({truth, predictions, spot}, index) => ({
      ...diagnosticsBySpot[index][g], error: Math.abs(truth[g] - predictions.molecular[g]), x: spot.x, y: spot.y
    }));
    const baseline = mean(rows.map(row => row.error));
    const risks = {};
    for (const key of Object.keys(signals)) {
      risks[key] = {
        quarter: retainedError(rows, key, 0.25), half: retainedError(rows, key, 0.5),
        threeQuarters: retainedError(rows, key, 0.75),
        stratified: compareAtSimilarLevels(rows, key),
        tiled: retainedError(rows, key, 0.5, 600)
      };
    }
    return {gene, baseline, risks};
  });
}
