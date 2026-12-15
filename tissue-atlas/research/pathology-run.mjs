import {readFileSync, writeFileSync} from "node:fs";
import {validate} from "../data.mjs";
import {mean, prepareStudy} from "./study.mjs";
import {arms, auditLabels, contextVariation, endpoints} from "./pathology.mjs";
import {boundaryAudit} from "./boundary.mjs";

const file = name => new URL(name, import.meta.url);
const studies = [..."ABCDEFGH"].map(id => {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  return {data, nodes: prepareStudy(data)};
});
const report = {};
const metrics = ["case,target,source,endpoint,eligible,positives,n,arm,auroc,average_precision"];

for (const endpoint of endpoints) {
  const cases = studies.map(study => auditLabels(studies, study.data.case, endpoint));
  const eligible = cases.filter(row => row.eligible);
  const summary = {};
  for (const arm of Object.keys(arms)) {
    summary[arm] = {
      auc: mean(eligible.map(row => row.scores[arm].auc)),
      ap: mean(eligible.map(row => row.scores[arm].ap))
    };
  }
  const overview = cases.map(row => {
    for (const [key, value] of Object.entries(row.scores)) {
      let source = row.near;
      if (key === "measured") source = row.section;
      if (key === "distant") source = row.far;
      metrics.push([row.case, row.section, source, endpoint, row.eligible, row.positives, row.count,
        key, value.auc, value.ap].join(","));
    }
    return {case: row.case, n: row.positives, eligible: row.eligible, auc: row.scores.adjacent.auc,
      shape: row.scores.geometry.auc, single: row.scores.single.auc, rotated: row.scores.rotated.auc,
      boundary: row.retainedBoundary, interior: row.retainedInterior};
  });
  report[endpoint] = {
    cases, summary, eligible: eligible.length,
    prevalence: mean(eligible.map(row => row.positives / row.count)),
    retainedBoundary: mean(eligible.map(row => row.retainedBoundary)),
    retainedInterior: mean(eligible.map(row => row.retainedInterior)),
    tiledBoundary: mean(eligible.map(row => row.tiledBoundary)),
    tiledInterior: mean(eligible.map(row => row.tiledInterior))
  };
  console.log(endpoint);
  console.table(overview);
  console.table(summary);
}
writeFileSync(file("pathology.csv"), metrics.join("\n") + "\n");
const tileSizes = [null, 0, 400, 600, 800, 1200, "contrast"];
const boundaryRows = ["case,section,gene,policy,mae,boundary_retained,interior_retained"];
const audit = studies.map((study, i) => {
  const annotation = report[endpoints[0]].cases[i];
  const results = boundaryAudit(study, annotation, tileSizes, contextVariation(studies, study));
  for (const {gene, tile, mae, boundary, interior} of results) {
    boundaryRows.push([study.data.case, annotation.section, gene, tile ?? "all", mae, boundary, interior].join(","));
  }
  return results;
});
report.boundaries = tileSizes.map(tile => {
  const byDonor = audit.map(results => results.filter(row => row.tile === tile));
  const average = key => mean(byDonor.map(rows => mean(rows.map(row => row[key]))));
  return {tile, mae: average("mae"), boundary: average("boundary"), interior: average("interior")};
});
console.table(report.boundaries);
writeFileSync(file("boundary.csv"), boundaryRows.join("\n") + "\n");
writeFileSync(file("pathology.json"), JSON.stringify(report, (_, value) => {
  if (typeof value === "number") return +value.toFixed(7);
  return value;
}) + "\n");
