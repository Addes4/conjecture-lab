import {distance, leastSquares, register, transform, defaults} from "../registration.mjs";

export const identity = {cos: 1, sin: 0, dx: 0, dy: 0};

export function inverse(model) {
  const {cos, sin, dx, dy} = model;
  return {cos, sin: -sin, dx: -cos * dx - sin * dy, dy: sin * dx - cos * dy};
}

export function compose(outer, inner) {
  const offset = transform(outer, {x: inner.dx, y: inner.dy});
  return {
    cos: outer.cos * inner.cos - outer.sin * inner.sin,
    sin: outer.cos * inner.sin + outer.sin * inner.cos,
    dx: offset.x, dy: offset.y
  };
}

export function bestFit(source, target, features, upright = false, method = defaults.method, allowFallback = false) {
  let best = null;
  // Score only on transport evidence. No histology, landmark or target
  // gene information is available to this selection rule.
  for (const init of ["centers", "axes", "flip"]) {
    const options = {...defaults, features, init, method};
    const fit = register(source, target, options);
    if (!fit.valid) continue;
    if (upright && fit.model.cos < Math.SQRT1_2) continue;
    const mass = fit.plan.reduce((sum, row) => sum + row.mass, 0);
    if (!best || mass > best.mass) best = {...fit, mass, init};
  }
  if (!best && allowFallback) return register(source, target, {...defaults, features, method});
  if (!best) throw new Error("No valid registration for this pair.");
  return best;
}

function anchors({center, radius}) {
  return [
    {x: center.x - radius, y: center.y}, {x: center.x + radius, y: center.y},
    {x: center.x, y: center.y - radius}, {x: center.x, y: center.y + radius}
  ];
}

function updatePose(node, index, constraints, poses) {
  const pairs = [];
  const weights = [];
  for (const {neighbor, local, remote, weight} of constraints) {
    const b = transform(poses[neighbor], remote);
    const error = distance(transform(poses[index], local), b);
    pairs.push({a: local, b});
    weights.push(weight * Math.min(1, node.radius * 0.1 / Math.max(error, 1e-9)));
  }
  return leastSquares(pairs, weights);
}

// Each edge is a relative pose. Express its disagreement as displacements
// at four virtual anchors, so rotations and translations share length units.
export function synchronize(nodes, edges) {
  const constraints = nodes.map(() => []);
  const poses = [identity];
  for (const {i, j, fit} of edges) {
    const weight = fit.mass / (j - i);
    if (j === i + 1) poses[j] = compose(poses[i], fit.model);
    for (const local of anchors(nodes[j])) {
      const remote = transform(fit.model, local);
      constraints[j].push({neighbor: i, local, remote, weight});
      constraints[i].push({neighbor: j, local: remote, remote: local, weight});
    }
  }
  // Fix the first plane to remove the arbitrary global rotation/translation.
  for (let pass = 0; pass < 40; pass++) {
    for (let i = 1; i < nodes.length; i++) {
      poses[i] = updatePose(nodes[i], i, constraints[i], poses);
    }
  }
  return poses;
}

export function poseGraph(nodes) {
  const edges = [];
  for (let i = 0; i < nodes.length; i++) {
    for (let j = i + 1; j <= Math.min(i + 2, nodes.length - 1); j++) {
      const fit = bestFit(nodes[j], nodes[i], "expression");
      edges.push({i, j, fit});
    }
  }
  const poses = synchronize(nodes, edges);
  const relative = (i, j) => compose(inverse(poses[i]), poses[j]);
  return {edges, poses, relative};
}

export function cycleErrors(nodes, graph) {
  const errors = [];
  for (let i = 0; i < nodes.length - 2; i++) {
    const edge = (a, b) => graph.edges.find(e => e.i === a && e.j === b).fit.model;
    const chain = compose(edge(i, i + 1), edge(i + 1, i + 2));
    const direct = edge(i, i + 2);
    const probes = anchors(nodes[i + 2]);
    const squared = probes.map(p => distance(transform(chain, p), transform(direct, p)) ** 2);
    errors.push(Math.sqrt(squared.reduce((sum, value) => sum + value, 0) / probes.length));
  }
  return errors;
}
