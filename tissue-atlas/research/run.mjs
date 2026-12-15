import {readFileSync, writeFileSync} from "node:fs";
import {randomStream, validate} from "../data.mjs";
import {evaluateField, gapExperiment, landmarkAudit, mean, models, prepareStudy} from "./study.mjs";
import {continuity} from "./continuity.mjs";
import {outlineAudit} from "./outline.mjs";

const path = name => new URL(name, import.meta.url);
const cases = [];
const results = ["case,hidden,spots,model,gene,pearson_r,mae"];
const landmarks = ["case,source,target,model,point,error_um"];
const routes = ["case,radius_um,bottleneck_rank,orders_at_least_as_strong,orders_with_route,orders_total,spot_ids_in_order"];
const sensitivity = ["case,hidden,omitted_point,model,mean_r"];
const footprints = ["case,hidden,left,right,model,rotation_degrees,footprint_dice,flank_landmark_rmse_um,mean_r"];

function bootstrap(deltas) {
  const random = randomStream(43212);
  const estimates = [];
  for (let iteration = 0; iteration < 10000; iteration++) {
    const resample = deltas.map(() => deltas[Math.floor(random() * deltas.length)]);
    estimates.push(mean(resample));
  }
  estimates.sort((a, b) => a - b);
  return {
    delta: mean(deltas), low: estimates[249], high: estimates[9749],
    wins: deltas.filter(value => value > 0).length
  };
}

function summarizeGap(data, nodes, middle) {
  const {records, metrics, fit} = gapExperiment(nodes, middle, data);
  const id = nodes[middle].section.id;
  const left = nodes[middle - 1];
  const right = nodes[middle + 1];
  const shapes = outlineAudit(left, right, fit);
  const scores = {};
  for (const [model, entries] of Object.entries(metrics)) {
    entries.forEach(({r, mae}, g) => {
      results.push([data.case, id, records.length, model, data.heldOut[g], r, mae].join(","));
    });
    const values = entries.map(row => row.r).filter(r => r !== null);
    const pose = fit.fits[model];
    const degrees = pose ? Math.atan2(pose.sin, pose.cos) * 180 / Math.PI : null;
    scores[model] = {r: mean(values), mae: mean(entries.map(row => row.mae)), genes: values.length, degrees};
    if (pose) {
      const {overlap, rmse} = shapes[model];
      footprints.push([data.case, id, left.section.id, right.section.id, model, degrees, overlap, rmse, mean(values)].join(","));
    }
  }
  const supported = records.filter(record => record.nearest <= 400).length;
  const omissions = [];
  for (let omit = 0; omit < 4; omit++) {
    const rescored = evaluateField(fit, nodes[middle], nodes[middle - 1], data, omit);
    const row = {};
    for (const [model, entries] of Object.entries(rescored.metrics)) {
      row[model] = mean(entries.map(entry => entry.r).filter(value => value !== null));
      sensitivity.push([data.case, id, omit + 1, model, row[model]].join(","));
    }
    omissions.push(row);
  }
  return {id, spots: records.length, supported, init: fit.init, scores, omissions, shapes};
}

for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(path(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  const gaps = [];
  for (let i = 1; i < nodes.length - 1; i++) gaps.push(summarizeGap(data, nodes, i));
  const audit = landmarkAudit(nodes);
  const scores = {};
  for (const model of Object.keys(models)) {
    const errors = [];
    for (const pair of audit.rows) {
      if (!pair.errors[model]) continue;
      pair.errors[model].forEach((error, i) => {
        landmarks.push([id, pair.id, pair.target, model, i + 1, error].join(","));
        errors.push(error);
      });
    }
    scores[model] = {
      r: mean(gaps.map(gap => gap.scores[model].r)),
      mae: mean(gaps.map(gap => gap.scores[model].mae)),
      rmse: errors.length ? Math.sqrt(mean(errors.map(value => value ** 2))) : null
    };
  }
  const spots = nodes.reduce((sum, node) => sum + node.section.cells.length, 0);
  const bridges = continuity(nodes, data);
  for (const row of bridges) {
    routes.push([id, row.radius, row.score, row.atLeast, row.possible, row.total,
      row.path.map(site => site.id).join(";")].join(","));
  }
  cases.push({id, spots, sections: nodes.length, gaps, cycles: audit.cycles, scores, bridges});
  console.log(id, "r:", Object.values(scores).map(score => score.r.toFixed(3)).join("  "));
}

const summary = {};
for (const model of Object.keys(models)) {
  const byCase = cases.map(row => row.scores[model]);
  summary[model] = {
    r: mean(byCase.map(score => score.r)),
    mae: mean(byCase.map(score => score.mae)),
    rmse: mean(byCase.map(score => score.rmse).filter(value => value !== null)),
    omitOne: [0, 1, 2, 3].map(i => mean(cases.map(row => mean(row.gaps.map(gap => gap.omissions[i][model]))))),
    vsGeometry: bootstrap(cases.map(row => row.scores[model].r - row.scores.geometry.r)),
    vsUpright: bootstrap(cases.map(row => row.scores[model].r - row.scores.upright.r))
  };
}
const gaps = cases.flatMap(row => row.gaps);
const report = {
  spots: cases.reduce((sum, row) => sum + row.spots, 0),
  probes: gaps.reduce((sum, gap) => sum + gap.spots, 0),
  supported: gaps.reduce((sum, gap) => sum + gap.supported, 0),
  summary, cases
};
writeFileSync(path("report.json"), JSON.stringify(report, null, 2) + "\n");
writeFileSync(path("genes.csv"), results.join("\n") + "\n");
writeFileSync(path("landmarks.csv"), landmarks.join("\n") + "\n");
writeFileSync(path("continuity.csv"), routes.join("\n") + "\n");
writeFileSync(path("sensitivity.csv"), sensitivity.join("\n") + "\n");
writeFileSync(path("footprints.csv"), footprints.join("\n") + "\n");
console.log(report.spots, "spots,", report.probes, "probes,", report.supported, "supported");
console.table(Object.entries(summary).map(([name, score]) => ({
  name, r: score.r, mae: score.mae, rmse: score.rmse, ...score.vsUpright
})));
