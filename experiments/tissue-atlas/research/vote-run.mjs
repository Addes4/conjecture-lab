import {readFileSync, writeFileSync} from "node:fs";
import {validate} from "../data.mjs";
import {prepareStudy, mean, evaluateAngle} from "./study.mjs";
import {crop, guidedFit, rotateNode} from "./compass.mjs";
import {transfer, voteFit} from "./votes.mjs";

const file = name => new URL(name, import.meta.url);
const rows = ["case,left,right,removed_edge,fraction,angle,model,margin,angle_error_degrees,landmark_rmse_um,heldout_r,heldout_mae,genes"];
const results = [];

function record(source, target, data, fraction, edge, degrees) {
  const rotated = rotateNode(source, degrees);
  const fits = {
    compass: guidedFit(rotated, target),
    footprintVotes: voteFit(rotated, target, true),
    expressionVotes: voteFit(rotated, target)
  };
  for (const [name, fit] of Object.entries(fits)) {
    if (!fit) throw new Error(`No fit for ${id} ${edge} ${name}`);
    const {angle, rmse} = evaluateAngle(rotated, target, fit.model);
    const external = transfer(rotated, target, fit.model, data);
    results.push({fraction, edge, name, angle, rmse, margin: fit.margin, r: external.r});
    rows.push([data.case, target.section.id, source.section.id, edge, fraction, degrees, name,
      fit.margin, angle, rmse, external.r, external.mae, external.genes].join(","));
  }
}

for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  for (let i = 2; i < nodes.length; i++) {
    const target = nodes[i - 2];
    const source = nodes[i];
    record(source, target, data, 0, "intact", 137);
    for (const fraction of [0.1, 0.2, 0.35]) {
      for (const edge of ["x-", "x+", "y-", "y+"]) {
        record(crop(source, edge, fraction, data), target, data, fraction, edge, 137);
      }
    }
  }
}

const summary = [];
for (const fraction of [0, 0.1, 0.2, 0.35]) {
  for (const name of ["compass", "footprintVotes", "expressionVotes"]) {
    const group = results.filter(row => row.name === name && row.fraction === fraction);
    summary.push({fraction, name, n: group.length, within10: group.filter(row => row.angle <= 10).length,
      reversed: group.filter(row => row.angle > 90).length, meanRmse: mean(group.map(row => row.rmse)),
      meanR: mean(group.map(row => row.r))});
  }
}
writeFileSync(file("votes.csv"), rows.join("\n") + "\n");
writeFileSync(file("votes.json"), JSON.stringify(summary, null, 2) + "\n");
console.table(summary);
