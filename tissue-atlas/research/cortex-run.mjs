import {readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {randomStream} from "../data.mjs";
import {prepare, transform} from "../registration.mjs";
import {rotateNode, guidedFit} from "./compass.mjs";
import {voteFit, transfer} from "./votes.mjs";
import {mean} from "./study.mjs";

const root = process.argv[2];
const suffix = process.argv.includes("--redact") ? "-redacted" : "";
if (!root) throw new Error("Supply the scratch directory prepared with cortex.py.");
const file = name => new URL(name, import.meta.url);
const versions = {};
for (const name of ["votes.mjs", "compass.mjs", "../registration.mjs", "study.mjs"]) {
  versions[name] = createHash("sha256").update(readFileSync(file(name))).digest("hex");
}
const random = randomStream(88091);
const methods = ["compass", "footprintVotes", "shuffledVotes", "expressionVotes"];
const rows = ["donor,reference,moving,cut_direction,rotation_deg,method,spots,labelled,coverage,agreement,heldout_r,heldout_mae,genes"];
const results = [];

function input(id) {
  return JSON.parse(readFileSync(join(root, `${id}${suffix}.json`), "utf8"));
}

function cutPlane(section, degrees) {
  if (degrees === null) return section;
  const radians = degrees * Math.PI / 180;
  const projection = point => point.x * Math.cos(radians) + point.y * Math.sin(radians);
  const sorted = [...section.cells].sort((a, b) => projection(a) - projection(b));
  const removed = new Set(sorted.slice(0, Math.floor(section.cells.length * 0.35)));
  return {...section, cells: section.cells.filter(spot => !removed.has(spot))};
}

function permuted(moving) {
  const profiles = moving.regions.map(region => region.expression);
  for (let i = profiles.length - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [profiles[i], profiles[j]] = [profiles[j], profiles[i]];
  }
  const regions = moving.regions.map((region, i) => ({...region, expression: profiles[i]}));
  return {...moving, regions};
}

// Score every annotated source location. Lack of a nearby reference spot
// or of a label at its nearest reference is a miss, not an exclusion.
function labelAgreement(moving, reference, model) {
  let labelled = 0;
  let covered = 0;
  let correct = 0;
  for (const cell of moving.section.cells) {
    if (!cell.layer) continue;
    labelled++;
    const p = transform(model, cell);
    let nearest;
    let limit = 200 ** 2;
    for (const candidate of reference.section.cells) {
      const squared = (candidate.x - p.x) ** 2 + (candidate.y - p.y) ** 2;
      if (squared < limit) {
        nearest = candidate;
        limit = squared;
      }
    }
    if (!nearest?.layer) continue;
    covered++;
    if (nearest.layer === cell.layer) correct++;
  }
  return {labelled, coverage: covered / labelled, agreement: correct / labelled};
}

function runPair(donor, left) {
  const data = input(left);
  const source = input(left + 1);
  const reference = prepare(data, data, ["Unannotated"]);
  for (const cut of [null, 45, 135, 225, 315]) {
    const cropped = cutPlane(source, cut);
    const pose = cut === null ? 0 : random() * 360;
    const moving = rotateNode(prepare(cropped, data, ["Unannotated"]), pose);
    const fits = {
      compass: guidedFit(moving, reference),
      footprintVotes: voteFit(moving, reference, true),
      shuffledVotes: voteFit(permuted(moving), reference),
      expressionVotes: voteFit(moving, reference)
    };
    for (const [method, fit] of Object.entries(fits)) {
      const labels = labelAgreement(moving, reference, fit.model);
      const genes = transfer(moving, reference, fit.model, data);
      results.push({donor, cut, method, ...labels, ...genes});
      rows.push([donor, left, left + 1, cut ?? "intact", pose, method, cropped.cells.length,
        labels.labelled, labels.coverage, labels.agreement, genes.r, genes.mae, genes.genes].join(","));
    }
  }
  return source.cells.length + data.cells.length;
}

let spots = 0;
for (const first of [151507, 151669, 151673]) {
  for (const left of [first, first + 2]) spots += runPair(first, left);
}

const summary = [];
for (const loss of [false, true]) {
  for (const method of methods) {
    const trials = results.filter(row => (row.cut !== null) === loss && row.method === method);
    const average = key => mean(trials.map(trial => trial[key]));
    summary.push({condition: loss ? "cropped" : "intact", method, n: trials.length,
      r: average("r"), mae: average("mae"), agreement: average("agreement"), coverage: average("coverage")});
  }
}
if (!suffix) {
  const provenance = readFileSync(join(root, "cortex-inputs.csv"), "utf8");
  writeFileSync(file("cortex-inputs.csv"), provenance.replaceAll("\r\n", "\n"));
}
writeFileSync(file(`cortex${suffix}.csv`), rows.join("\n") + "\n");
writeFileSync(file(`cortex${suffix}.json`), JSON.stringify({spots, versions, summary}, null, 2) + "\n");
console.log("External Visium spots:", spots);
console.table(summary);
