import {rigid, register, defaults, transform, prepare} from "../registration.mjs";

// A signed direction for each non-target feature: the spatial first moment
// of its standardized region profile, normalized by the tissue RMS radius.
export function moments(node) {
  const {regions, center, radius} = node;
  return regions[0].expression.map((_, g) => {
    let average = 0;
    for (const region of regions) average += region.mass * region.expression[g];
    let x = 0;
    let y = 0;
    let variance = 0;
    for (const region of regions) {
      const delta = region.expression[g] - average;
      const weight = region.mass * delta;
      x += weight * (region.x - center.x);
      y += weight * (region.y - center.y);
      variance += weight * delta;
    }
    if (variance < 1e-14) return {x: 0, y: 0};
    const scale = radius * Math.sqrt(variance);
    return {x: x / scale, y: y / scale};
  });
}

export function compass(source, target, permutation) {
  const a = moments(source);
  const b = moments(target);
  let dot = 0;
  let cross = 0;
  let magnitude = 0;
  b.forEach((right, i) => {
    const left = a[permutation ? permutation[i] : i];
    dot += left.x * right.x + left.y * right.y;
    cross += left.x * right.y - left.y * right.x;
    magnitude += Math.hypot(left.x, left.y) * Math.hypot(right.x, right.y);
  });
  if (!magnitude) return null;
  const angle = Math.atan2(cross, dot);
  const coherence = Math.hypot(cross, dot) / magnitude;
  return {angle, coherence, model: rigid(angle, source.center, target.center)};
}

export function rotateNode(node, degrees) {
  const angle = degrees * Math.PI / 180;
  const pose = rigid(angle, node.center, node.center);
  const rotate = point => ({...point, ...transform(pose, point)});
  const theta = node.angle + angle;
  return {
    ...node, angle: Math.atan2(Math.sin(2 * theta), Math.cos(2 * theta)) / 2,
    regions: node.regions.map(rotate),
    section: {...node.section, cells: node.section.cells.map(rotate), landmarks: node.section.landmarks.map(rotate)}
  };
}

export function crop(source, edge, fraction, data) {
  const axis = edge[0];
  const direction = edge[1] === "+" ? -1 : 1;
  const ordered = [...source.section.cells].sort((a, b) => direction * (a[axis] - b[axis]));
  const removed = new Set(ordered.slice(0, Math.floor(fraction * ordered.length)));
  const cells = source.section.cells.filter(cell => !removed.has(cell));
  return prepare({...source.section, cells}, data, ["Unannotated"]);
}

function starts(source, target, features) {
  const fits = [];
  for (const init of ["centers", "axes", "flip"]) {
    const result = register(source, target, {...defaults, features, init});
    if (!result.valid) continue;
    const mass = result.plan.reduce((sum, row) => sum + row.mass, 0);
    fits.push({mass, model: result.model});
  }
  return fits.sort((a, b) => b.mass - a.mass);
}

function inHemisphere(model, direction) {
  return model.cos * direction.model.cos + model.sin * direction.model.sin > 0;
}

// Use the molecular direction to choose a hemisphere, not as the final
// angle. Starts relative to this direction rotate with the input slide.
export function guidedFit(source, target, direction = compass(source, target), options = defaults) {
  if (!direction) return null;
  return angularSearch(source, target, [-30, -15, 0, 15, 30], direction, options);
}

export function angularSearch(source, target, angles, direction = null, options = defaults) {
  let best;
  let bestMass = 0;
  for (const offset of angles) {
    const angle = (direction?.angle ?? 0) + offset * Math.PI / 180;
    const fit = register(source, target, {...options, features: "expression", init: "angle", angle});
    if (!fit.valid || (direction && !inHemisphere(fit.model, direction))) continue;
    const mass = fit.plan.reduce((sum, row) => sum + row.mass, 0);
    if (mass > bestMass) {
      bestMass = mass;
      best = {...fit, angle, mass, coherence: direction?.coherence};
    }
  }
  return best;
}

export function rotationTrial(source, target, degrees, permutation) {
  const rotated = rotateNode(source, degrees);
  const geometry = starts(rotated, target, "geometry");
  const expression = starts(rotated, target, "expression");
  const direction = compass(rotated, target);
  const control = compass(rotated, target, permutation);
  const options = {...defaults, init: "angle", angle: direction.angle};
  const byShape = register(rotated, target, {...options, features: "geometry"});
  const byExpression = register(rotated, target, {...options, features: "expression"});
  return {
    rotated, coherence: direction.coherence,
    models: {
      geometry: geometry[0]?.model,
      upright: geometry.find(fit => fit.model.cos >= Math.SQRT1_2)?.model,
      expression: expression[0]?.model,
      guarded: expression.find(fit => inHemisphere(fit.model, direction))?.model,
      uniform: angularSearch(rotated, target, [0, 72, 144, 216, 288])?.model,
      wrongCompass: guidedFit(rotated, target, control)?.model,
      guided: guidedFit(rotated, target, direction)?.model,
      compass: direction.model,
      compassGeometry: byShape.valid ? byShape.model : null,
      compassExpression: byExpression.valid ? byExpression.model : null,
      shuffled: control.model
    }
  };
}

