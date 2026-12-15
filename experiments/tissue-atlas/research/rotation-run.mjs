import {readFileSync, writeFileSync} from "node:fs";
import {randomStream, validate} from "../data.mjs";
import {mean, prepareStudy, evaluateAngle} from "./study.mjs";
import {rotationTrial} from "./compass.mjs";

const file = name => new URL(name, import.meta.url);
const random = randomStream(2749);
const tailRandom = randomStream(8271);
const results = ["case,hidden,applied_degrees,model,coherence,angle_error_degrees,landmark_rmse_um"];
const trials = [];
const adjacent = [];
const rows = ["case,left,right,applied_degrees,model,coherence,angle_error_degrees,landmark_rmse_um"];

for (const id of "ABCDEFGH") {
  const data = validate(JSON.parse(readFileSync(file(`series/${id}.json`), "utf8")));
  const nodes = prepareStudy(data);
  for (let i = 1; i < nodes.length; i++) {
    // Fix the mismatched gene identities for all rotations of a given pair.
    const permutation = nodes[0].regions[0].expression.map((_, g) => g);
    const draw = i === nodes.length - 1 ? tailRandom : random;
    for (let j = permutation.length - 1; j > 0; j--) {
      const other = Math.floor(draw() * (j + 1));
      [permutation[j], permutation[other]] = [permutation[other], permutation[j]];
    }
    const hidden = nodes[i].section.id;
    for (let degrees = 0; degrees < 360; degrees += 30) {
      for (const step of [1, 2]) {
        const target = nodes[i - 1];
        const source = nodes[i - 1 + step];
        if (!source) continue;
        const trial = rotationTrial(source, target, degrees, permutation);
        const scores = {};
        for (const [key, pose] of Object.entries(trial.models)) {
          const score = evaluateAngle(trial.rotated, target, pose);
          scores[key] = score;
          const metrics = [degrees, key, trial.coherence, score?.angle, score?.rmse];
          if (step === 2) results.push([id, hidden, ...metrics].join(","));
          else rows.push([id, target.section.id, source.section.id, ...metrics].join(","));
        }
        if (step === 2) trials.push({id, hidden, degrees, scores, coherence: trial.coherence});
        else adjacent.push({id, degrees, scores});
      }
    }
  }
}

function summarize(entries) {
  const summary = {};
  for (const key of Object.keys(entries[0].scores)) {
    const valid = entries.filter(trial => trial.scores[key]);
    const angles = valid.map(trial => trial.scores[key].angle).sort((a, b) => a - b);
    summary[key] = {
      valid: valid.length, tested: entries.length,
      within10: angles.filter(angle => angle <= 10).length,
      reversed: angles.filter(angle => angle > 90).length,
      medianDegrees: mean([angles[Math.floor((angles.length - 1) / 2)], angles[Math.floor(angles.length / 2)]]),
      meanRmse: mean(valid.map(trial => trial.scores[key].rmse))
    };
  }
  return summary;
}
const summary = summarize(trials);
const neighbors = summarize(adjacent);
writeFileSync(file("rotations.csv"), results.join("\n") + "\n");
writeFileSync(file("adjacent-rotations.csv"), rows.join("\n") + "\n");
writeFileSync(file("rotations.json"), JSON.stringify({summary, trials, neighbors}) + "\n");
console.table(summary);
console.table(neighbors);
