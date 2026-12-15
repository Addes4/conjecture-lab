import {rigid, transform} from "../registration.mjs";
import {correlation} from "../benchmark.mjs";
import {sample, mean} from "./study.mjs";

// Form locally distinctive expression fingerprints from registration genes
// only. Standardize each feature within plane before comparing neighborhoods.
function descriptors(node) {
  const means = node.regions[0].expression.map((_, g) =>
    node.regions.reduce((sum, region) => sum + region.mass * region.expression[g], 0));
  const deviations = means.map((average, g) => {
    let variance = 0;
    for (const region of node.regions) variance += region.mass * (region.expression[g] - average) ** 2;
    return Math.sqrt(variance);
  });
  return node.regions.map(region => {
    const centered = means.map((average, g) => {
      if (deviations[g] < 1e-8) return 0;
      return (region.expression[g] - average) / deviations[g];
    });
    const length = Math.hypot(...centered);
    return centered.map(value => value / (length || 1));
  });
}

function voteWeights(source, target, geometryOnly) {
  const left = descriptors(source);
  const right = descriptors(target);
  const weights = new Float64Array(left.length * right.length);
  left.forEach((a, i) => {
    right.forEach((b, j) => {
      let similarity = 0;
      for (let g = 0; g < a.length; g++) similarity += a[g] * b[g];
      const score = geometryOnly ? 1 : 0.35 + similarity;
      weights[i * right.length + j] = source.regions[i].mass * target.regions[j].mass * score;
    });
  });
  return weights;
}

function normalized(node, scale) {
  return node.regions.map(region => ({
    x: (region.x - node.center.x) / scale,
    y: (region.y - node.center.y) / scale
  }));
}

function rotate(points, angle) {
  const cos = Math.cos(angle);
  const sin = Math.sin(angle);
  return points.map(p => ({x: cos * p.x - sin * p.y, y: sin * p.x + cos * p.y}));
}

const size = 43;
const center = (size - 1) / 2;
const step = 0.075;
const bandwidth = 0.19;
const kernel = Array.from({length: 9}, (_, k) => Math.exp(-0.5 * (k * step / bandwidth) ** 2));

function blur(histogram, horizontal) {
  const output = new Float64Array(histogram.length);
  const stride = horizontal ? 1 : size;
  for (let i = 0; i < histogram.length; i++) {
    if (!histogram[i]) continue;
    const position = horizontal ? i % size : Math.floor(i / size);
    const start = Math.max(-position, 1 - kernel.length);
    const last = Math.min(size - 1 - position, kernel.length - 1);
    for (let k = start; k <= last; k++) {
      output[i + k * stride] += histogram[i] * kernel[Math.abs(k)];
    }
  }
  return output;
}

// At fixed angle every candidate region pair votes for exactly one
// translation. Splat bilinearly, then convolve a small histogram rather
// than recomputing a dense transport plan for every possible displacement.
function sweep(a, b, weights, angle) {
  const moving = rotate(a, angle);
  const grid = new Float64Array(size * size);
  let index = 0;
  for (const p of moving) {
    for (const q of b) {
      const weight = weights[index++];
      const x = (q.x - p.x) / step + center;
      const y = (q.y - p.y) / step + center;
      if (x < 0 || y < 0 || x >= size - 1 || y >= size - 1) continue;
      const offset = Math.floor(y) * size + Math.floor(x);
      const dx = x - Math.floor(x);
      const dy = y - Math.floor(y);
      grid[offset] += weight * (1 - dx) * (1 - dy);
      grid[offset + 1] += weight * dx * (1 - dy);
      grid[offset + size] += weight * (1 - dx) * dy;
      grid[offset + size + 1] += weight * dx * dy;
    }
  }
  const smoothed = blur(blur(grid, true), false);
  let best = {score: -Infinity};
  for (let i = 0; i < smoothed.length; i++) {
    const x = (i % size - center) * step;
    const y = (Math.floor(i / size) - center) * step;
    if (x * x + y * y > 1 || smoothed[i] <= best.score) continue;
    best = {score: smoothed[i], angle, x, y};
  }
  return best;
}

function exact(a, b, weights, pose) {
  let score = 0;
  let index = 0;
  for (const p of rotate(a, pose.angle)) {
    const x = p.x + pose.x;
    const y = p.y + pose.y;
    for (const q of b) {
      const d = (q.x - x) ** 2 + (q.y - y) ** 2;
      const weight = weights[index++];
      if (d < 20 * bandwidth ** 2) score += weight * Math.exp(-0.5 * d / bandwidth ** 2);
    }
  }
  return score;
}

function refine(a, b, weights, start) {
  let pose = {...start, score: exact(a, b, weights, start)};
  for (const scale of [1, 0.5, 0.25, 0.125, 0.0625]) {
    for (let sweep = 0; sweep < 3; sweep++) {
      const before = pose.score;
      for (const key of ["x", "y", "angle"]) {
        const delta = scale * (key === "angle" ? Math.PI / 36 : step);
        const origin = pose[key];
        for (const value of [origin - delta, origin + delta]) {
          const candidate = {...pose, [key]: value};
          candidate.score = exact(a, b, weights, candidate);
          if (candidate.score > pose.score) pose = candidate;
        }
      }
      if (pose.score === before) break;
    }
  }
  return pose;
}

export function voteFit(source, target, geometryOnly = false) {
  const a = normalized(source, target.radius);
  const b = normalized(target, target.radius);
  const weights = voteWeights(source, target, geometryOnly);
  const peaks = [];
  for (let degrees = 0; degrees < 360; degrees += 10) {
    peaks.push(sweep(a, b, weights, degrees * Math.PI / 180));
  }
  peaks.sort((first, second) => second.score - first.score);
  const strongest = peaks[0];
  const rival = peaks.find(peak => Math.cos(peak.angle - strongest.angle) < 0.5);
  const candidates = [strongest, rival].map(peak => refine(a, b, weights, peak));
  candidates.sort((first, second) => second.score - first.score);
  const [best, other] = candidates;
  const to = {x: target.center.x + target.radius * best.x, y: target.center.y + target.radius * best.y};
  return {
    model: rigid(best.angle, source.center, to),
    margin: (best.score - other.score) / Math.max(1e-12, Math.abs(best.score)),
    profile: peaks.map(peak => ({degrees: Math.round(peak.angle * 180 / Math.PI), score: peak.score}))
  };
}

// Score from the intact plane at registered positions of all retained
// source spots. No scoring frame, landmarks or hidden-plane data enter.
export function transfer(source, target, model, data) {
  const indices = data.heldOut.map(gene => data.genes.indexOf(gene));
  const field = target.section.cells.map(spot => ({
    x: spot.x, y: spot.y, values: indices.map(g => spot.expression[g])
  }));
  const pairs = indices.map(() => []);
  for (const spot of source.section.cells) {
    const forecast = sample(field, transform(model, spot));
    indices.forEach((g, i) => pairs[i].push([spot.expression[g], forecast.values[i]]));
  }
  const scores = pairs.map(correlation).filter(value => value !== null);
  return {
    r: mean(scores), genes: scores.length,
    mae: mean(pairs.map(gene => mean(gene.map(([truth, prediction]) => Math.abs(truth - prediction)))))
  };
}
