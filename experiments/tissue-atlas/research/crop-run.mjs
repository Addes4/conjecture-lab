import {readFileSync, writeFileSync} from "node:fs";
import {validate} from "../data.mjs";
import {prepareStudy, mean, evaluateAngle} from "./study.mjs";
import {crop, rotationTrial} from "./compass.mjs";

const file = name => new URL(name, import.meta.url);
const results = ["case,left,right,removed_edge,fraction,angle,model,coherence,error_degrees,rmse_um"];
const observations = [];

// Re-partition after a contiguous crop rather than deleting pre-fitted
// neighborhoods. Keep all independent fiducials to audit extrapolation.
for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  for (let i = 2; i < nodes.length; i++) {
    const target = nodes[i - 2];
    const source = nodes[i];
    for (const fraction of [0.1, 0.2, 0.35]) {
      for (const edge of ["x-", "x+", "y-", "y+"]) {
        const cropped = crop(source, edge, fraction, data);
        const reversed = cropped.regions[0].expression.map((_, g, genes) => genes.length - g - 1);
        const trial = rotationTrial(cropped, target, 137, reversed);
        for (const key of ["geometry", "expression", "uniform", "guided"]) {
          const score = evaluateAngle(trial.rotated, target, trial.models[key]);
          const row = [id, target.section.id, source.section.id, edge, fraction, 137, key, trial.coherence,
            score?.angle, score?.rmse];
          results.push(row.join(","));
          observations.push({fraction, key, score});
        }
      }
    }
  }
}

const summary = [];
for (const fraction of [0.1, 0.2, 0.35]) {
  for (const key of ["geometry", "expression", "uniform", "guided"]) {
    const trials = observations.filter(row => row.fraction === fraction && row.key === key);
    const valid = trials.filter(row => row.score);
    summary.push({
      fraction, key, n: trials.length, valid: valid.length,
      within10: valid.filter(row => row.score.angle <= 10).length,
      reversed: valid.filter(row => row.score.angle > 90).length,
      meanRmse: mean(valid.map(row => row.score.rmse))
    });
  }
}
writeFileSync(file("crops.csv"), results.join("\n") + "\n");
writeFileSync(file("crops.json"), JSON.stringify(summary, null, 2) + "\n");
console.table(summary);
