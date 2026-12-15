import {distance, transform} from "../registration.mjs";
import {bestFit} from "./poses.mjs";
import {mean, sample, scoringFrame} from "./study.mjs";
import {quota} from "./risk.mjs";

export const endpoints = ["invasive cancer", "immune infiltrate"];
export const arms = {
  adjacent: "Neighbor · H&E placement",
  geometry: "Neighbor · geometry only",
  single: "Neighbor · single gene",
  distant: "Farthest plane",
  measured: "Same plane reference",
  rotated: "180° control"
};

function usable(cell) {
  return cell.pathology && cell.pathology !== "undetermined";
}

function standardized(section) {
  const means = section.cells[0].expression.map((_, g) => mean(section.cells.map(c => c.expression[g])));
  const sd = means.map((avg, g) => Math.sqrt(mean(section.cells.map(c => (c.expression[g] - avg) ** 2))));
  return section.cells.map(cell => cell.expression.map((v, g) => (v - means[g]) / (sd[g] || 1)));
}

function annotated(study) {
  return study.nodes.find(node => node.section.cells.some(usable));
}

function contrast(section, endpoint) {
  const expression = standardized(section);
  const positive = [];
  const negative = [];
  section.cells.forEach((cell, index) => {
    if (!usable(cell)) return;
    if (cell.pathology === endpoint) positive.push(expression[index]);
    else negative.push(expression[index]);
  });
  if (positive.length < 10 || negative.length < 10) return null;
  return expression[0].map((_, g) => mean(positive.map(row => row[g])) - mean(negative.map(row => row[g])));
}

// One contrast vector per donor. A large tissue section must not dominate
// the weights, and the evaluated donor contributes no labels or counts.
export function signature(studies, excluded, endpoint) {
  const training = [];
  for (const study of studies) {
    if (study.data.case === excluded) continue;
    const direction = contrast(annotated(study).section, endpoint);
    if (direction) training.push({id: study.data.case, direction});
  }
  const weights = training[0].direction.map((_, g) => mean(training.map(row => row.direction[g])));
  return {weights, training: training.map(row => row.id)};
}

function field(node, weights, gene) {
  const expression = standardized(node.section);
  return node.section.cells.map((spot, i) => {
    const score = expression[i].reduce((sum, value, g) => sum + value * weights[g], 0);
    return {x: spot.x, y: spot.y, values: [score, expression[i][gene]]};
  });
}

export function contextVariation(studies, study) {
  const {data, nodes} = study;
  const target = annotated(study);
  const near = nodes.find(node => node !== target);
  const {weights} = signature(studies, data.case, "invasive cancer");
  const context = field(near, weights, 0);
  const frame = scoringFrame(target, near);
  return target.section.cells.map(spot => sample(context, transform(frame, spot), true).variances[0]);
}

// Tied scores share one threshold. Average precision uses the precision
// after the entire tie enters the retained set, not trapezoidal PR area.
export function ranking(rows, key) {
  const positives = rows.filter(row => row.positive).length;
  const negatives = rows.length - positives;
  if (!positives || !negatives) return {auc: null, ap: null};
  const sorted = [...rows].sort((a, b) => b[key] - a[key]);
  let hits = 0;
  let pairs = 0;
  let ap = 0;
  let i = 0;
  while (i < sorted.length) {
    let end = i;
    let extra = 0;
    while (end < sorted.length && sorted[end][key] === sorted[i][key]) {
      if (sorted[end].positive) extra++;
      end++;
    }
    const tiedNegatives = end - i - extra;
    hits += extra;
    pairs += extra * (negatives - (end - hits) + 0.5 * tiedNegatives);
    ap += extra / positives * hits / end;
    i = end;
  }
  return {auc: pairs / (positives * negatives), ap};
}

function atTransition(spot, known) {
  return known.some(other => spot.pathology !== other.pathology && distance(spot, other) <= 300);
}

export function auditLabels(studies, id, endpoint) {
  const study = studies.find(item => item.data.case === id);
  const target = annotated(study);
  const observed = study.nodes.filter(node => node !== target);
  const separation = node => Math.abs(node.section.z - target.section.z);
  observed.sort((a, b) => separation(a) - separation(b));
  const near = observed[0];
  const far = observed.at(-1);
  const known = target.section.cells.filter(usable);
  const {weights, training} = signature(studies, id, endpoint);
  const marker = endpoint === "immune infiltrate" ? "IGKC" : "ERBB2";
  const g = study.data.genes.indexOf(marker);
  const nearField = field(near, weights, g);
  const farField = field(far, weights, g);
  const ownField = field(target, weights, g);
  const nearPose = scoringFrame(target, near);
  const farPose = scoringFrame(target, far);
  const shapePose = bestFit(target, near, "geometry", true).model;
  const rows = known.map(spot => {
    const probe = transform(nearPose, spot);
    const opposite = {x: 2 * near.center.x - probe.x, y: 2 * near.center.y - probe.y};
    const neighbor = sample(nearField, probe, true);
    return {
      id: spot.id, x: spot.x, y: spot.y, positive: spot.pathology === endpoint, transition: atTransition(spot, known),
      adjacent: neighbor.values[0], single: neighbor.values[1],
      spread: Math.sqrt(neighbor.variances[0]),
      geometry: sample(nearField, transform(shapePose, spot)).values[0],
      distant: sample(farField, transform(farPose, spot)).values[0],
      measured: sample(ownField, spot).values[0],
      rotated: sample(nearField, opposite).values[0]
    };
  });
  const positives = rows.filter(row => row.positive).length;
  const eligible = positives >= 10 && rows.length - positives >= 10;
  const scores = {};
  for (const key of Object.keys(arms)) scores[key] = ranking(rows, key);
  const global = quota(rows, "spread", 0.5);
  const tiled = quota(rows, "spread", 0.5, 600);
  rows.forEach((row, i) => {
    row.retained = global[i];
    row.tiled = tiled[i];
  });
  function retention(transition, key) {
    const group = rows.filter(row => row.transition === transition);
    return mean(group.map(row => row[key]));
  }
  return {
    case: id, section: target.section.id, near: near.section.id, far: far.section.id,
    separation: separation(near), farSeparation: separation(far),
    endpoint, training, marker, eligible, positives, count: rows.length, scores,
    retainedBoundary: retention(true, "retained"), retainedInterior: retention(false, "retained"),
    tiledBoundary: retention(true, "tiled"), tiledInterior: retention(false, "tiled"), rows
  };
}
