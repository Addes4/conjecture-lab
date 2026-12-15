import {readFileSync, writeFileSync} from "node:fs";
import {randomStream, validate} from "../data.mjs";
import {prepare} from "../registration.mjs";
import {prepareStudy, mean, evaluateAngle} from "./study.mjs";
import {guidedFit, rotateNode} from "./compass.mjs";
import {transfer, voteFit} from "./votes.mjs";

const file = name => new URL(name, import.meta.url);
const random = randomStream(88091);
const rows = ["case,left,right,cut_direction,angle,model,margin,angle_error_degrees,landmark_rmse_um,heldout_r,heldout_mae,genes"];
const results = [];

function obliqueCut(source, data, angle) {
  const projection = point => point.x * Math.cos(angle) + point.y * Math.sin(angle);
  const ranked = [...source.section.cells].sort((a, b) => projection(a) - projection(b));
  const removed = new Set(ranked.slice(0, Math.floor(0.35 * ranked.length)));
  const cells = source.section.cells.filter(spot => !removed.has(spot));
  return prepare({...source.section, cells}, data, ["Unannotated"]);
}

function breakAssociation(node) {
  // Retain entire profile vectors and all locations but destroy their
  // association. This tests whether the gain comes from spatial biology.
  const profiles = node.regions.map(region => region.expression);
  for (let i = profiles.length - 1; i > 0; i--) {
    const other = Math.floor(random() * (i + 1));
    [profiles[i], profiles[other]] = [profiles[other], profiles[i]];
  }
  const regions = node.regions.map((region, i) => ({...region, expression: profiles[i]}));
  return {...node, regions};
}

for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  for (let i = 1; i < nodes.length; i++) {
    const target = nodes[i - 1];
    const original = nodes[i];
    for (const cut of [45, 135, 225, 315]) {
      const angle = 360 * random();
      const moving = rotateNode(obliqueCut(original, data, cut * Math.PI / 180), angle);
      const fits = {
        compass: guidedFit(moving, target),
        footprintVotes: voteFit(moving, target, true),
        shuffledVotes: voteFit(breakAssociation(moving), target),
        expressionVotes: voteFit(moving, target)
      };
      for (const [name, fit] of Object.entries(fits)) {
        const score = evaluateAngle(moving, target, fit?.model);
        const external = fit && transfer(moving, target, fit.model, data);
        results.push({id, name, score, external});
        rows.push([id, target.section.id, original.section.id, cut, angle, name,
          fit?.margin, score?.angle, score?.rmse, external?.r, external?.mae, external?.genes].join(","));
      }
    }
  }
}
const summary = {};
for (const name of ["compass", "footprintVotes", "shuffledVotes", "expressionVotes"]) {
  const group = results.filter(row => row.name === name);
  const valid = group.filter(row => row.score);
  const byDonor = [..."ABCDEFGH"].map(id => valid.filter(row => row.id === id));
  summary[name] = {
    valid: valid.length, total: group.length,
    within10: valid.filter(row => row.score.angle <= 10).length,
    reversed: valid.filter(row => row.score.angle > 90).length,
    meanRmse: mean(valid.map(row => row.score.rmse)),
    donorMeanRmse: mean(byDonor.map(subset => mean(subset.map(row => row.score.rmse)))),
    donorMeanR: mean(byDonor.map(subset => mean(subset.map(row => row.external.r)))),
    donorMeanMae: mean(byDonor.map(subset => mean(subset.map(row => row.external.mae))))
  };
}
writeFileSync(file("oblique.csv"), rows.join("\n") + "\n");
writeFileSync(file("oblique.json"), JSON.stringify(summary, null, 2) + "\n");
console.table(summary);
