import {distance, prepare, register, transform} from "./registration.mjs";

export const methods = ["Huber", "RANSAC", "Least squares"];
export const features = {
  geometry: "Geometry",
  expression: "Geometry + expression",
  combined: "Geometry + expression + cell types"
};

export function simulate(reference, damage, data, types) {
  const {center, radius} = reference;
  const cells = [];
  const truth = [];
  const angle = 17 * Math.PI / 180;
  for (const cell of reference.section.cells) {
    let x = (cell.x - center.x) / radius;
    let y = (cell.y - center.y) / radius;
    if (damage === "loss" && x > 0.85) continue;
    if (damage === "tear" && Math.abs(y - x * 0.4) < 0.12 && x > -0.35) continue;
    if (damage === "fold" && x > 0.85) x = 1.7 - x;
    if (damage === "warp") y += 0.14 * Math.sin(x * 3);
    truth.push(cell);
    cells.push({
      ...cell,
      x: center.x + radius * (x * Math.cos(angle) - y * Math.sin(angle) + 0.21),
      y: center.y + radius * (x * Math.sin(angle) + y * Math.cos(angle) - 0.12)
    });
  }
  if (cells.length < 3) throw new Error("Too few observations after perturbation.");
  const source = prepare({cells, landmarks: []}, data, types);
  return {source, target: reference, truth};
}

export function correlation(pairs) {
  if (pairs.length < 3) return null;
  let sumX = 0;
  let sumY = 0;
  for (const [x, y] of pairs) {
    sumX += x;
    sumY += y;
  }
  const meanX = sumX / pairs.length;
  const meanY = sumY / pairs.length;
  let xx = 0;
  let yy = 0;
  let xy = 0;
  for (const [x, y] of pairs) {
    xx += (x - meanX) ** 2;
    yy += (y - meanY) ** 2;
    xy += (x - meanX) * (y - meanY);
  }
  if (!xx || !yy) return null;
  return xy / Math.sqrt(xx * yy);
}

export function evaluate(pairs, options, data) {
  const errors = [];
  const heldOut = data.heldOut.map(gene => ({index: data.genes.indexOf(gene), values: []}));
  let matchedSource = 0;
  let matchedTarget = 0;
  let sourceCount = 0;
  let targetCount = 0;
  let valid = 0;
  for (const {source, target, truth} of pairs) {
    const result = register(source, target, options);
    sourceCount += source.regions.length;
    targetCount += target.regions.length;
    if (!result.valid) continue;
    valid++;
    if (truth) {
      source.section.cells.forEach((point, i) => {
        errors.push(distance(transform(result.model, point), truth[i]));
      });
    } else {
      for (const point of source.section.landmarks) {
        const expected = target.section.landmarks.find(landmark => landmark.id === point.id);
        if (expected) errors.push(distance(transform(result.model, point), expected));
      }
    }
    const received = new Set();
    result.plan.forEach(({mass, links}, i) => {
      if (!mass) return;
      matchedSource++;
      for (const link of links) received.add(link.index);
      for (const gene of heldOut) {
        let prediction = 0;
        for (const {index, weight} of links) {
          prediction += weight / mass * target.regions[index].means[gene.index];
        }
        gene.values.push([source.regions[i].means[gene.index], prediction]);
      }
    });
    matchedTarget += received.size;
  }
  const correlations = heldOut.map(gene => correlation(gene.values)).filter(value => value !== null);
  const mean = values => values.reduce((sum, value) => sum + value, 0) / values.length;
  return {
    method: options.method, fit: options.smooth ? "Smooth" : "Rigid", features: features[options.features],
    validPairs: valid, pairs: pairs.length, observations: errors.length,
    rmse: errors.length ? Math.sqrt(mean(errors.map(d => d * d))) : null,
    sourceCoverage: 100 * matchedSource / sourceCount,
    targetCoverage: 100 * matchedTarget / targetCount,
    correlation: correlations.length ? mean(correlations) : null
  };
}

export function renderTable(rows, simulation, observations = "Cells") {
  const best = Math.min(...rows.filter(row => row.validPairs === row.pairs && row.rmse !== null).map(row => row.rmse));
  const body = rows.map(row => `
    <tr>
      <td>${row.method}</td><td>${row.fit}</td><td>${row.features}</td>
      <td class="numeric">${row.validPairs}/${row.pairs}</td>
      <td class="numeric">${row.observations.toLocaleString("en-US")}</td>
      <td class="numeric ${row.rmse === best ? "best" : ""}">${row.rmse?.toFixed(2) ?? "—"}</td>
      <td class="numeric">${row.sourceCoverage.toFixed(1)}% / ${row.targetCoverage.toFixed(1)}%</td>
      <td class="numeric">${row.correlation?.toFixed(3) ?? "—"}</td>
    </tr>`).join("");
  return `<table><thead><tr>
    <th>Estimator</th><th>Transform</th><th>Matching cost</th><th>Pairs</th>
    <th>${simulation ? observations : "Landmarks"}</th><th>RMSE (µm)</th>
    <th>Source / target</th><th>Held-out r</th></tr></thead><tbody>${body}</tbody></table>`;
}
