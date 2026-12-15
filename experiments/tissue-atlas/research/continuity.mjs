import {distance, transform} from "../registration.mjs";
import {bestFit} from "./poses.mjs";

export const radii = [150, 200, 250, 300];

function ranks(cells, gene) {
  const values = cells.map(spot => spot.expression[gene]);
  const sorted = [...values].sort((a, b) => a - b);
  return values.map(value => {
    if (!value) return 0;
    const mid = (sorted.indexOf(value) + sorted.lastIndexOf(value) + 1) / 2;
    return mid / values.length;
  });
}

// A marker transition, not a segmented tumor boundary. Both markers
// were withheld from the matching cost.
export function candidates(section, data) {
  const cells = section.cells;
  const edge = ranks(cells, data.genes.indexOf("KRT19"));
  const signal = ranks(cells, data.genes.indexOf("IGKC"));
  const sites = [];
  cells.forEach((spot, index) => {
    if (!signal[index]) return;
    const high = edge[index] >= 0.75;
    const transition = cells.some((neighbor, j) =>
      high !== (edge[j] >= 0.75) && distance(spot, neighbor) <= 300);
    if (transition) sites.push({spot, score: signal[index]});
  });
  return sites;
}

function buildNetwork(nodes, data) {
  const sites = nodes.map(node => candidates(node.section, data));
  const links = nodes.map(() => nodes.map(() => []));
  // Compute every unordered pair before looking at section order. Permuting
  // the layers changes the allowable route, not the alignments or spot ranks.
  for (let i = 0; i < nodes.length; i++) {
    for (let j = i + 1; j < nodes.length; j++) {
      const geometry = bestFit(nodes[j], nodes[i], "geometry", true);
      const molecular = bestFit(nodes[j], nodes[i], "expression");
      sites[j].forEach(({spot}, b) => {
        const geo = transform(geometry.model, spot);
        const expr = transform(molecular.model, spot);
        sites[i].forEach(({spot: target}, a) => {
          const d = Math.max(distance(target, geo), distance(target, expr));
          if (d > Math.max(...radii)) return;
          links[i][j].push({from: a, to: b, d});
          links[j][i].push({from: b, to: a, d});
        });
      });
    }
  }
  return {sites, links};
}

// Widest path on a layered DAG. For each destination keep the best
// minimum rank along any route reaching it, plus the predecessor for audit.
export function widestPath({sites, links}, order, radius) {
  let values = sites[order[0]].map(site => site.score);
  const history = [];
  for (let i = 1; i < order.length; i++) {
    const next = sites[order[i]];
    const scores = new Float64Array(next.length);
    const previous = new Int32Array(next.length).fill(-1);
    for (const {from, to, d} of links[order[i - 1]][order[i]]) {
      if (d > radius) continue;
      const strength = Math.min(values[from], next[to].score);
      if (strength > scores[to]) {
        scores[to] = strength;
        previous[to] = from;
      }
    }
    values = scores;
    history.push(previous);
  }
  const score = Math.max(0, ...values);
  if (!score) return {score, path: []};
  let index = values.indexOf(score);
  const path = [];
  for (let i = order.length - 1; i >= 0; i--) {
    const site = sites[order[i]][index];
    path.unshift({id: site.spot.id, score: site.score});
    if (i) index = history[i - 1][index];
  }
  return {score, path};
}

function orders(remaining, prefix = []) {
  if (!remaining.length) return prefix[0] < prefix.at(-1) ? [prefix] : [];
  const results = [];
  for (const index of remaining) {
    const rest = remaining.filter(i => i !== index);
    results.push(...orders(rest, [...prefix, index]));
  }
  return results;
}

export function continuity(nodes, data) {
  const network = buildNetwork(nodes, data);
  const actual = nodes.map((_, i) => i);
  const alternatives = orders(actual);
  return radii.map(radius => {
    const {score, path} = widestPath(network, actual, radius);
    let atLeast = 0;
    let possible = 0;
    for (const order of alternatives) {
      const other = widestPath(network, order, radius);
      if (other.score >= score) atLeast++;
      if (other.score > 0) possible++;
    }
    return {radius, score, path, atLeast, possible, total: alternatives.length};
  });
}
