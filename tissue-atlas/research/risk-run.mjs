import {readFileSync, writeFileSync} from "node:fs";
import {validate} from "../data.mjs";
import {gapExperiment, mean, prepareStudy} from "./study.mjs";
import {signals, riskExperiment} from "./risk.mjs";

const file = name => new URL(name, import.meta.url);
const columns = ["quarter", "half", "threeQuarters", "stratified", "tiled"];
const records = ["case,section,gene,diagnostic,all_mae,mae_25,mae_50,mae_75,mae_50_within_expression_decile,mae_50_local"];
const cases = [];

for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  const folds = [];
  for (let i = 1; i < nodes.length - 1; i++) {
    const experiment = gapExperiment(nodes, i, data);
    const scores = riskExperiment(experiment, data.heldOut);
    folds.push(...scores);
    for (const {gene, baseline, risks} of scores) {
      for (const [key, risk] of Object.entries(risks)) {
        const row = [id, nodes[i].section.id, gene, key, baseline, ...columns.map(c => risk[c])];
        records.push(row.join(","));
      }
    }
  }
  const row = {id, baseline: mean(folds.map(fold => fold.baseline)), scores: {}};
  for (const signal of Object.keys(signals)) {
    row.scores[signal] = {};
    for (const column of columns) {
      row.scores[signal][column] = mean(folds.map(fold => fold.risks[signal][column]));
    }
  }
  cases.push(row);
}

const baseline = mean(cases.map(row => row.baseline));
const summary = {};
for (const signal of Object.keys(signals)) {
  const scores = {};
  for (const column of columns) {
    scores[column] = mean(cases.map(row => row.scores[signal][column]));
  }
  scores.wins = cases.filter(row => row.scores[signal].half < row.baseline).length;
  scores.stratifiedWins = cases.filter(row => row.scores[signal].stratified < row.baseline).length;
  summary[signal] = scores;
}
writeFileSync(file("risk.csv"), records.join("\n") + "\n");
writeFileSync(file("risk.json"), JSON.stringify({baseline, cases, summary}, null, 2) + "\n");
console.log("All probes MAE:", baseline);
console.table(summary);
