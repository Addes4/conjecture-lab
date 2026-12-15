import {randomStream} from "./data.mjs";

export const defaults = {
  method: "Huber", smooth: false, features: "combined", init: "axes", penalty: 1
};

const squareDistance = (a, b) => (a.x - b.x) ** 2 + (a.y - b.y) ** 2;
export const distance = (a, b) => Math.sqrt(squareDistance(a, b));

function centroid(points, weights) {
  let x = 0;
  let y = 0;
  let mass = 0;
  points.forEach((point, i) => {
    x += point.x * weights[i];
    y += point.y * weights[i];
    mass += weights[i];
  });
  return {x: x / mass, y: y / mass};
}

function moments(points, weights) {
  const center = centroid(points, weights);
  let cross = 0;
  let difference = 0;
  let spread = 0;
  points.forEach((point, i) => {
    const x = point.x - center.x;
    const y = point.y - center.y;
    cross += 2 * weights[i] * x * y;
    difference += weights[i] * (x * x - y * y);
    spread += weights[i] * (x * x + y * y);
  });
  return {center, angle: Math.atan2(cross, difference) / 2, radius: Math.sqrt(spread)};
}

// Use compact spatial neighborhoods. Gene expression and annotations never
// influence partitioning, so the geometry-only control uses identical regions.
function partition(cells, center) {
  const count = Math.min(80, Math.max(4, Math.ceil(cells.length / 6)));
  const nearest = new Float64Array(cells.length).fill(Infinity);
  const membership = new Uint16Array(cells.length);
  let centers = [];
  let next = center;
  for (let i = 0; i < count; i++) {
    centers.push(next);
    let farthest = 0;
    const candidate = next;
    cells.forEach((cell, index) => {
      nearest[index] = Math.min(nearest[index], squareDistance(candidate, cell));
      if (nearest[index] > farthest) {
        farthest = nearest[index];
        next = cell;
      }
    });
    if (!farthest) break;
  }
  for (let pass = 0; pass < 3; pass++) {
    const groups = centers.map(() => []);
    cells.forEach((cell, index) => {
      let best = Infinity;
      for (let i = 0; i < centers.length; i++) {
        const d = squareDistance(cell, centers[i]);
        if (d < best) {
          membership[index] = i;
          best = d;
        }
      }
      groups[membership[index]].push(index);
    });
    centers = groups.filter(group => group.length).map(indices => {
      const points = indices.map(i => cells[i]);
      const center = centroid(points, points.map(p => p.weight));
      return {...center, indices};
    });
  }
  centers.forEach((region, i) => {
    for (const index of region.indices) membership[index] = i;
  });
  return {regions: centers, membership};
}

function profile(values) {
  const total = values.reduce((sum, value) => sum + value, 0);
  return values.map(value => Math.sqrt(value / (total || 1)));
}

export function prepare(section, data, types) {
  const {cells} = section;
  const total = cells.reduce((sum, cell) => sum + cell.weight, 0);
  const shape = moments(cells, cells.map(cell => cell.weight / total));
  const groups = partition(cells, shape.center);
  for (const region of groups.regions) {
    const histogram = types.map(() => 0);
    const means = data.genes.map(() => 0);
    let mass = 0;
    for (const index of region.indices) {
      const cell = cells[index];
      mass += cell.weight;
      if (cell.type !== "Unannotated") histogram[types.indexOf(cell.type)] += cell.weight;
      cell.expression.forEach((value, g) => {
        means[g] += cell.weight * value;
      });
    }
    region.mass = mass / total;
    region.means = means.map(sum => sum / mass);
    region.expression = profile(region.means.filter((_, g) => !data.heldOut.includes(data.genes[g])));
    region.types = profile(histogram);
  }
  return {...shape, ...groups, section};
}

function featureDistance(a, b) {
  if (!a.some(Boolean) || !b.some(Boolean)) return 0;
  let cost = 0;
  for (let i = 0; i < a.length; i++) cost += (a[i] - b[i]) ** 2;
  return cost / 2;
}

function featureCosts(source, target, features) {
  const costs = new Float64Array(source.length * target.length);
  if (features === "geometry") return costs;
  source.forEach((a, i) => {
    target.forEach((b, j) => {
      let cost = 4 * featureDistance(a.expression, b.expression);
      if (features === "combined") cost += 3 * featureDistance(a.types, b.types);
      costs[i * target.length + j] = cost;
    });
  });
  return costs;
}

// Generalized Sinkhorn scaling with KL-relaxed marginals and entropy
// relative to the independent coupling. T is not a permutation.
function transport(source, target, model, costs, scale, temperature) {
  const kernel = new Float64Array(costs.length);
  const rows = new Float64Array(source.length);
  const cols = new Float64Array(target.length).fill(1);
  const exponent = 0.95 / (0.95 + temperature);
  source.forEach((region, i) => {
    const p = transform(model, region);
    for (let j = 0; j < target.length; j++) {
      const k = i * target.length + j;
      const cost = squareDistance(p, target[j]) / scale ** 2 + costs[k];
      kernel[k] = Math.exp(-cost / temperature) * region.mass * target[j].mass;
    }
  });
  for (let iteration = 0; iteration < 20; iteration++) {
    for (let i = 0; i < rows.length; i++) {
      let sum = 0;
      for (let j = 0; j < cols.length; j++) sum += kernel[i * cols.length + j] * cols[j];
      rows[i] = (source[i].mass / Math.max(sum, 1e-40)) ** exponent;
    }
    cols.fill(0);
    for (let i = 0; i < rows.length; i++) {
      for (let j = 0; j < cols.length; j++) cols[j] += kernel[i * cols.length + j] * rows[i];
    }
    for (let j = 0; j < cols.length; j++) {
      cols[j] = (target[j].mass / Math.max(cols[j], 1e-40)) ** exponent;
    }
  }
  // Check both marginals. A weakly supported region in the intact section
  // should not become a bridge over a tear in the other one.
  const received = new Float64Array(target.length);
  for (let i = 0; i < rows.length; i++) {
    for (let j = 0; j < cols.length; j++) {
      const k = i * cols.length + j;
      kernel[k] *= rows[i] * cols[j];
      received[j] += kernel[k];
    }
  }
  return source.map((region, i) => {
    const links = [];
    let mass = 0;
    for (let j = 0; j < cols.length; j++) {
      if (received[j] < target[j].mass * 0.25) continue;
      const weight = kernel[i * cols.length + j];
      if (weight < region.mass * 0.001) continue;
      mass += weight;
      links.push({index: j, weight});
    }
    if (mass < 0.25 * region.mass) return {links: [], mass: 0};
    links.sort((a, b) => b.weight - a.weight);
    const destination = centroid(links.map(link => target[link.index]), links.map(link => link.weight));
    return {links, mass, destination};
  });
}

export function rigid(angle, from, to) {
  const cos = Math.cos(angle);
  const sin = Math.sin(angle);
  return {cos, sin, dx: to.x - cos * from.x + sin * from.y, dy: to.y - sin * from.x - cos * from.y};
}

export function transform(model, point) {
  const {cos, sin, dx, dy} = model;
  const x = point.x * cos - point.y * sin + dx;
  const y = point.x * sin + point.y * cos + dy;
  if (!model.warp) return {x, y};
  let total = model.penalty;
  let shiftX = 0;
  let shiftY = 0;
  for (const knot of model.warp) {
    const weight = knot.weight * Math.exp(-squareDistance(point, knot) / model.bandwidth);
    total += weight;
    shiftX += weight * knot.shiftX;
    shiftY += weight * knot.shiftY;
  }
  return {x: x + shiftX / total, y: y + shiftY / total};
}

export function leastSquares(pairs, weights) {
  const from = centroid(pairs.map(p => p.a), weights);
  const to = centroid(pairs.map(p => p.b), weights);
  let cross = 0;
  let dot = 0;
  pairs.forEach(({a, b}, i) => {
    const x = a.x - from.x;
    const y = a.y - from.y;
    cross += weights[i] * (x * (b.y - to.y) - y * (b.x - to.x));
    dot += weights[i] * (x * (b.x - to.x) + y * (b.y - to.y));
  });
  return rigid(Math.atan2(cross, dot), from, to);
}

function consensus(pairs, threshold) {
  const random = randomStream(73);
  let best = 0;
  let weights = pairs.map(p => p.mass);
  for (let i = 0; i < 64; i++) {
    const first = pairs[Math.floor(random() * pairs.length)];
    const second = pairs[Math.floor(random() * pairs.length)];
    if (distance(first.a, second.a) < threshold) continue;
    const candidate = leastSquares([first, second], [1, 1]);
    let score = 0;
    const inliers = pairs.map(({a, b, mass}) => {
      if (distance(transform(candidate, a), b) > threshold) return 0;
      score += mass;
      return mass;
    });
    if (score > best && inliers.filter(Boolean).length >= 2) {
      best = score;
      weights = inliers;
    }
  }
  return weights;
}

function fit(pairs, options, scale, smooth) {
  let weights = pairs.map(p => p.mass);
  if (options.method === "RANSAC") weights = consensus(pairs, scale * 0.49);
  const steps = options.method === "Huber" ? 5 : 1;
  let model;
  for (let i = 0; i < steps; i++) {
    model = leastSquares(pairs, weights);
    if (i + 1 < steps) {
      weights = pairs.map(({a, b, mass}) => {
        const residual = distance(transform(model, a), b);
        return mass * Math.min(1, scale * 0.26 / residual);
      });
    }
  }
  if (smooth) {
    model.bandwidth = 2 * (scale * 0.95) ** 2;
    model.penalty = options.penalty;
    model.warp = pairs.map(({a, b}, i) => {
      const predicted = transform(model, a);
      return {x: a.x, y: a.y, shiftX: b.x - predicted.x, shiftY: b.y - predicted.y,
        weight: weights[i] / a.mass};
    });
  }
  return model;
}

export function register(source, target, options = defaults) {
  const scale = target.radius * 0.31;
  let angle = target.angle - source.angle;
  if (options.init === "centers") angle = 0;
  if (options.init === "flip") angle += Math.PI;
  if (options.init === "angle") angle = options.angle;
  let model = rigid(angle, source.center, target.center);
  const costs = featureCosts(source.regions, target.regions, options.features);
  let plan;
  const steps = options.smooth ? 14 : 10;
  for (let i = 0; i <= steps; i++) {
    const temperature = Math.max(0.135, 0.48 - i * 0.055);
    plan = transport(source.regions, target.regions, model, costs, scale, temperature);
    const pairs = [];
    plan.forEach((row, index) => {
      if (row.mass) pairs.push({a: source.regions[index], b: row.destination, mass: row.mass});
    });
    if (pairs.length < 2) return {model, plan, valid: false};
    if (i < steps) model = fit(pairs, options, scale, i >= 10);
  }
  return {model, plan, valid: true};
}

// Attach correspondence evidence to an externally estimated pose without
// moving that pose toward a different optimum.
export function evidenceAt(source, target, model, features) {
  const costs = featureCosts(source.regions, target.regions, features);
  const plan = transport(source.regions, target.regions, model, costs, target.radius * 0.31, 0.135);
  return {model, plan, valid: plan.filter(row => row.mass > 0).length >= 2};
}

export function alignStack(prepared, options) {
  return prepared.map((source, i) => {
    if (i === 0) return null;
    return register(source, prepared[i - 1], options);
  });
}

export function projectToFirst(stack, index, point) {
  for (let i = index; i > 0; i--) point = transform(stack[i].model, point);
  return point;
}

export function incidentLinks(stack, index, region) {
  const results = [];
  const previous = stack[index];
  if (previous?.valid) {
    for (const link of previous.plan[region].links) {
      results.push({...link, section: index - 1});
    }
  }
  const next = stack[index + 1];
  if (next?.valid) {
    next.plan.forEach((row, i) => {
      const edge = row.links.find(link => link.index === region);
      if (edge) results.push({index: i, section: index + 1, weight: edge.weight});
    });
  }
  return results.sort((a, b) => b.weight - a.weight);
}
