import {defaults, distance, leastSquares, prepare, register, transform} from "../registration.mjs";
import {correlation} from "../benchmark.mjs";
import {bestFit, cycleErrors, identity, poseGraph} from "./poses.mjs";
import {guidedFit} from "./compass.mjs";

export const models = {
  copy: "Left plane only",
  shift: "Center translation",
  geometry: "Geometry OT",
  upright: "Geometry ±45°",
  molecular: "Expression OT",
  guided: "Compass OT",
  smooth: "Smooth OT",
  graph: "Pose graph",
  rotated: "180° control"
};

export function mean(values) {
  if (!values.length) return null;
  return values.reduce((sum, value) => sum + value, 0) / values.length;
}

export function prepareStudy(data) {
  // Never use the tissue labels as annotations: only one slide per tumor
  // has labels, and some are derived observations of the endpoint itself.
  return data.sections.map(section => prepare(section, data, ["Unannotated"]));
}

function projectSpots(node, model, indices) {
  return node.section.cells.map(spot => ({
    ...transform(model, spot), values: indices.map(g => spot.expression[g])
  }));
}

// The hidden section is not an argument to this function. Only the order of
// the gap is known. All HER2ST triplets are equally spaced within a tumor.
export function fitGap(observed, leftIndex, indices) {
  const left = observed[leftIndex];
  const right = observed[leftIndex + 1];
  const graph = poseGraph(observed);
  const molecular = graph.edges.find(edge => edge.i === leftIndex && edge.j === leftIndex + 1).fit;
  const smooth = register(right, left, {
    ...defaults, features: "expression", init: molecular.init, smooth: true
  });
  if (!smooth.valid) throw new Error("Insufficient support for the smooth fit.");
  const fits = {
    shift: {...identity, dx: left.center.x - right.center.x, dy: left.center.y - right.center.y},
    geometry: bestFit(right, left, "geometry").model,
    upright: bestFit(right, left, "geometry", true).model,
    molecular: molecular.model,
    guided: guidedFit(right, left).model,
    smooth: smooth.model,
    graph: graph.relative(leftIndex, leftIndex + 1)
  };
  const fields = {};
  for (const [name, model] of Object.entries(fits)) {
    fields[name] = projectSpots(right, model, indices);
  }
  return {
    left: projectSpots(left, identity, indices), center: left.center, fields, fits,
    init: molecular.init, leftIndex
  };
}

export function sample(field, point, variance = false) {
  let closest = Infinity;
  const distances = [];
  for (const spot of field) {
    const squared = (spot.x - point.x) ** 2 + (spot.y - point.y) ** 2;
    distances.push(squared);
    closest = Math.min(closest, squared);
  }
  const sums = field[0].values.map(() => 0);
  const squares = variance ? field[0].values.map(() => 0) : null;
  let total = 0;
  for (let i = 0; i < field.length; i++) {
    // One spot pitch. Subtracting the minimum avoids underflow far from tissue.
    const weight = Math.exp(-(distances[i] - closest) / (2 * 200 ** 2));
    if (weight < 1e-6) continue;
    total += weight;
    for (let g = 0; g < sums.length; g++) {
      const value = field[i].values[g];
      sums[g] += weight * value;
      if (squares) squares[g] += weight * value ** 2;
    }
  }
  const values = sums.map(value => value / total);
  const variances = squares?.map((sum, g) => Math.max(0, sum / total - values[g] ** 2));
  return {values, nearest: Math.sqrt(closest), variances};
}

function blend(a, b) {
  return a.map((value, i) => (value + b[i]) / 2);
}

export function predict(fit, point) {
  const left = sample(fit.left, point);
  const predictions = {copy: left.values};
  let nearest;
  for (const [name, field] of Object.entries(fit.fields)) {
    const right = sample(field, point);
    predictions[name] = blend(left.values, right.values);
    if (name === "molecular") nearest = Math.max(left.nearest, right.nearest);
  }
  const rotated = {x: 2 * fit.center.x - point.x, y: 2 * fit.center.y - point.y};
  predictions.rotated = blend(sample(fit.left, rotated).values, sample(fit.fields.molecular, rotated).values);
  return {predictions, nearest};
}

function commonLandmarks(source, target) {
  const pairs = [];
  for (const a of source.section.landmarks) {
    const b = target.section.landmarks.find(p => p.id === a.id);
    if (b) pairs.push({a, b});
  }
  return pairs;
}

// This map is used to locate evaluation probes, never to fit the flanks.
export function scoringFrame(hidden, left, omit = -1) {
  const pairs = commonLandmarks(hidden, left);
  if (omit >= 0) pairs.splice(omit, 1);
  if (pairs.length < 2) throw new Error("Independent scoring frame needs at least two shared fiducials.");
  return leastSquares(pairs, pairs.map(() => 1));
}

export function evaluateAngle(source, target, model) {
  if (!model) return null;
  const reference = scoringFrame(source, target);
  const delta = Math.atan2(model.sin, model.cos) - Math.atan2(reference.sin, reference.cos);
  const angle = Math.abs(Math.atan2(Math.sin(delta), Math.cos(delta))) * 180 / Math.PI;
  const errors = source.section.landmarks.map(point => {
    const expected = target.section.landmarks.find(p => p.id === point.id);
    return distance(transform(model, point), expected);
  });
  return {angle, rmse: Math.sqrt(mean(errors.map(error => error ** 2)))};
}

export function gapExperiment(nodes, middle, data) {
  const indices = data.heldOut.map(gene => data.genes.indexOf(gene));
  const observed = nodes.filter((_, i) => i !== middle);
  const fit = fitGap(observed, middle - 1, indices);
  return evaluateField(fit, nodes[middle], nodes[middle - 1], data);
}

export function evaluateField(fit, hidden, left, data, omit = -1) {
  const indices = data.heldOut.map(gene => data.genes.indexOf(gene));
  const frame = scoringFrame(hidden, left, omit);
  const records = hidden.section.cells.map(spot => {
    const point = transform(frame, spot);
    const {predictions, nearest} = predict(fit, point);
    const truth = indices.map(g => spot.expression[g]);
    return {spot, truth, predictions, nearest};
  });
  const metrics = {};
  for (const name of Object.keys(models)) {
    metrics[name] = indices.map((_, g) => {
      const pairs = records.map(row => [row.truth[g], row.predictions[name][g]]);
      return {
        r: correlation(pairs),
        mae: mean(pairs.map(([a, b]) => Math.abs(a - b)))
      };
    });
  }
  return {records, metrics, frame, fit};
}

export function landmarkAudit(nodes) {
  const graph = poseGraph(nodes);
  const rows = [];
  for (const {i, j, fit} of graph.edges) {
    if (j !== i + 1) continue;
    const source = nodes[j];
    const target = nodes[i];
    const pairs = commonLandmarks(source, target);
    const fits = {
      shift: {...identity, dx: target.center.x - source.center.x, dy: target.center.y - source.center.y},
      geometry: bestFit(source, target, "geometry").model,
      upright: bestFit(source, target, "geometry", true).model,
      molecular: fit.model,
      guided: guidedFit(source, target).model,
      smooth: register(source, target, {...defaults, init: fit.init, features: "expression", smooth: true}).model,
      graph: graph.relative(i, j)
    };
    const errors = {};
    for (const [name, model] of Object.entries(fits)) {
      errors[name] = pairs.map(({a, b}) => distance(transform(model, a), b));
    }
    rows.push({id: source.section.id, target: target.section.id, errors});
  }
  return {rows, cycles: cycleErrors(nodes, graph)};
}
