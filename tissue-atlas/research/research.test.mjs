import test from "node:test";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {validate} from "../data.mjs";
import {distance, transform} from "../registration.mjs";
import {compose, identity, inverse, synchronize} from "./poses.mjs";
import {gapExperiment, mean, prepareStudy, evaluateAngle} from "./study.mjs";
import {quota, retainedError} from "./risk.mjs";
import {auditLabels, ranking} from "./pathology.mjs";
import {continuity, widestPath} from "./continuity.mjs";
import {compass, crop, guidedFit, rotateNode, rotationTrial} from "./compass.mjs";
import {dice, footprint} from "./outline.mjs";
import {transfer, voteFit} from "./votes.mjs";

function read(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function close(actual, expected, tolerance = 1e-8) {
  assert.ok(Math.abs(actual - expected) < tolerance, `${actual} differs from ${expected}`);
}

const studies = [..."ABCDEFGH"].map(id => {
  const data = validate(read(`series/${id}.json`));
  return {data, nodes: prepareStudy(data)};
});

test("released panel, coordinates and counts are consistent across all 36 sections", () => {
  let count = 0;
  let planes = 0;
  for (const {data} of studies) {
    assert.equal(data.heldOut.length, 12);
    assert.equal(data.genes.length - data.heldOut.length, 32);
    assert.equal(data.sections.filter(s => s.cells.some(c => c.pathology)).length, 1);
    data.sections.forEach((section, i) => {
      planes++;
      assert.equal(section.z, i * (data.case <= "D" ? 32 : 16));
      assert.equal(section.landmarks.length, 4);
      assert.equal(new Set(section.cells.map(c => c.id)).size, section.cells.length);
      for (const spot of section.cells) {
        count++;
        spot.counts.forEach((value, g) => {
          close(spot.expression[g], Math.log1p(value * 10000 / spot.depth), 0.0000051);
        });
      }
    });
  }
  assert.equal(planes, 36);
  assert.equal(count, 13618);
});

test("corrupting every hidden measurement changes scores but no prediction or pose", () => {
  const {nodes, data} = studies[3];
  const before = gapExperiment(nodes, 1, data);
  const altered = structuredClone(data);
  for (const spot of altered.sections[1].cells) {
    spot.expression.fill(0);
    spot.counts.fill(0);
  }
  const after = gapExperiment(prepareStudy(altered), 1, altered);
  assert.deepEqual(before.fit.fits, after.fit.fits);
  assert.deepEqual(before.records.map(row => row.predictions), after.records.map(row => row.predictions));
  assert.ok(after.metrics.molecular.every(metric => metric.r === null));
  const saved = read("report.json").cases[3].gaps[0];
  for (const [key, entries] of Object.entries(before.metrics)) {
    close(mean(entries.map(entry => entry.r)), saved.scores[key].r);
  }
});

test("pose graph uses skip information without moving the fixed reference", () => {
  const nodes = Array.from({length: 3}, () => ({center: {x: 0, y: 0}, radius: 100}));
  const edge = (i, j, dx) => ({i, j, fit: {model: {...identity, dx}, mass: 1}});
  const poses = synchronize(nodes, [edge(0, 1, 12), edge(0, 2, 20), edge(1, 2, 12)]);
  assert.deepEqual(poses[0], identity);
  assert.ok(poses[2].dx > 20 && poses[2].dx < 24);
  const rigid = {cos: 0.6, sin: 0.8, dx: 240, dy: -172};
  const point = {x: 18, y: 560};
  close(distance(point, transform(compose(inverse(rigid), rigid), point)), 0);
});

test("spatial quotas preserve coverage, including ties and singleton tiles", () => {
  const rows = [
    {x: 0, y: 0, risk: 1, error: 3},
    {x: 20, y: 100, risk: 1, error: 9},
    {x: 900, y: 0, risk: 3, error: 30}
  ];
  close(retainedError(rows, "risk", 0.5), 6);
  const weights = quota(rows, "risk", 0.5, 400);
  close(weights.reduce((a, b) => a + b), 1.5);
  close(weights[2], 0.5);
  const report = read("risk.json");
  close(report.baseline, read("report.json").summary.molecular.mae);
});

test("label ranking handles constant scores, absent classes and ties", () => {
  const rows = [{positive: true, x: 1}, {positive: false, x: 1}, {positive: false, x: 0}];
  assert.deepEqual(ranking(rows, "x"), {auc: 0.75, ap: 0.5});
  assert.deepEqual(ranking(rows.slice(1), "x"), {auc: null, ap: null});
  rows[2].x = 1;
  assert.deepEqual(ranking(rows, "x"), {auc: 0.5, ap: 1 / 3});
});

test("pathology transfer uses neither the target donor for training nor the annotated plane's expression", () => {
  const endpoint = "immune infiltrate";
  const before = auditLabels(studies, "H", endpoint);
  const changed = structuredClone(studies[7].data);
  for (const cell of changed.sections[0].cells) cell.expression.fill(0);
  const after = auditLabels([...studies.slice(0, 7), {data: changed, nodes: prepareStudy(changed)}], "H", endpoint);
  assert.deepEqual(before.training, ["E", "F", "G"]);
  for (const key of ["adjacent", "geometry", "single", "distant", "rotated"]) {
    assert.deepEqual(before.rows.map(row => row[key]), after.rows.map(row => row[key]));
  }
  close(after.scores.measured.auc, 0.5);
  close(before.scores.adjacent.auc, read("pathology.json")[endpoint].cases[7].scores.adjacent.auc, 1e-7);
});

test("bottleneck route rejects an isolated high signal and missing planes", () => {
  const sites = [[0.7, 0.9], [0.8, 0.3], [1]].map(plane => plane.map((score, i) => ({score, spot: {id: i}})));
  const links = [[[], [{from: 0, to: 0, d: 120}, {from: 1, to: 1, d: 100}]],
    [[], [], [{from: 0, to: 0, d: 120}, {from: 1, to: 0, d: 100}]]];
  const route = radius => widestPath({sites, links}, [0, 1, 2], radius);
  assert.equal(route(130).score, 0.7);
  assert.equal(route(100).score, 0.3);
  assert.deepEqual(route(90).path, []);
});

test("order controls reproduce the six-plane and three-plane enumerations", () => {
  const report = read("report.json");
  for (const index of [0, 4]) {
    const {nodes, data} = studies[index];
    const rows = continuity(nodes, data);
    assert.deepEqual(rows, report.cases[index].bridges);
    for (const row of rows) {
      assert.equal(row.total, nodes.length === 6 ? 360 : 3);
      assert.ok(row.atLeast >= 1 && row.atLeast <= row.total);
    }
  }
});

test("molecular direction and guided fit rotate with the input, including a non-grid angle", () => {
  const {nodes} = studies[3];
  const target = nodes[3];
  const source = nodes[5];
  const rotated = rotateNode(source, 137);
  const reference = guidedFit(source, target);
  const moved = guidedFit(rotated, target);
  close(moved.coherence, reference.coherence);
  source.section.landmarks.forEach((point, i) => {
    const a = transform(reference.model, point);
    const b = transform(moved.model, rotated.section.landmarks[i]);
    close(distance(a, b), 0, 1e-5);
  });
  const empty = {...source, regions: source.regions.map(r => ({...r, expression: []}))};
  assert.equal(compass(empty, empty), null);
});

test("half-turn and crop failure reproduce both sides of the compass result", () => {
  const example = studies[3].nodes;
  const target = example[3];
  const trial = rotationTrial(example[5], target, 180);
  assert.ok(evaluateAngle(trial.rotated, target, trial.models.expression).angle > 170);
  assert.ok(evaluateAngle(trial.rotated, target, trial.models.guided).angle < 3);
  const {nodes, data} = studies[5];
  const cropped = crop(nodes[2], "y+", 0.35, data);
  const failed = rotationTrial(cropped, nodes[0], 137);
  assert.ok(evaluateAngle(failed.rotated, nodes[0], failed.models.guided).angle > 90);
});

test("high mask overlap does not certify the order of independent landmarks", () => {
  const {nodes, data} = studies[3];
  const {fit} = gapExperiment(nodes, 3, data);
  const reference = footprint(fit.left);
  const geometry = dice(reference, footprint(fit.fields.geometry));
  const upright = dice(reference, footprint(fit.fields.upright));
  assert.ok(geometry > 0.9 && geometry > upright);
  const first = evaluateAngle(nodes[4], nodes[2], fit.fits.geometry);
  const second = evaluateAngle(nodes[4], nodes[2], fit.fits.upright);
  assert.ok(first.rmse > 4000 && second.rmse < 250);
});

test("regional votes recover the F crop without fiducials or evaluation genes", () => {
  const {nodes, data} = studies[5];
  const target = nodes[0];
  const source = rotateNode(crop(nodes[2], "y+", 0.35, data), 137);
  const fit = voteFit(source, target);
  const score = evaluateAngle(source, target, fit.model);
  assert.ok(score.angle < 10);
  assert.ok(score.rmse < 700);
  const normal = transfer(source, target, fit.model, data);
  const altered = structuredClone(data);
  for (const section of altered.sections) {
    section.landmarks = [];
    for (const spot of section.cells) {
      for (const gene of data.heldOut) spot.expression[data.genes.indexOf(gene)] = 0;
    }
  }
  const masked = prepareStudy(altered);
  const changed = rotateNode(crop(masked[2], "y+", 0.35, altered), 137);
  assert.deepEqual(voteFit(changed, masked[0]), fit);
  assert.equal(transfer(changed, masked[0], fit.model, altered).r, null);
  assert.ok(normal.r > 0);
});

test("diagonal challenges are paired, and macro summaries give each donor equal weight", () => {
  const raw = readFileSync(new URL("oblique.csv", import.meta.url), "utf8").trim().split("\n").slice(1);
  const trials = new Map();
  const byCase = new Map();
  for (const line of raw) {
    const row = line.split(",");
    const key = row.slice(0, 5).join(",");
    if (!trials.has(key)) trials.set(key, new Set());
    trials.get(key).add(row[5]);
    if (row[5] !== "expressionVotes") continue;
    if (!byCase.has(row[0])) byCase.set(row[0], []);
    byCase.get(row[0]).push(Number(row[9]));
  }
  assert.equal(trials.size, 112);
  assert.ok([...trials.values()].every(set => set.size === 4));
  assert.equal(byCase.size, 8);
  close(mean([...byCase.values()].map(mean)), read("oblique.json").expressionVotes.donorMeanR);
});

test("external comparison uses frozen source and balanced, paired primary and redacted trials", () => {
  const report = read("cortex.json");
  for (const [name, expected] of Object.entries(report.versions)) {
    const source = readFileSync(new URL(name, import.meta.url));
    assert.equal(createHash("sha256").update(source).digest("hex"), expected);
  }
  const load = name => readFileSync(new URL(name, import.meta.url), "utf8").trim()
    .split("\n").slice(1).map(line => line.split(","));
  const primary = load("cortex.csv");
  const redacted = load("cortex-redacted.csv");
  assert.equal(primary.length, 120);
  assert.deepEqual(primary.map(row => row.slice(0, 8)), redacted.map(row => row.slice(0, 8)));
  assert.ok(primary.every(row => row[12] === "12"));
  assert.ok(redacted.every(row => row[12] === "11"));
  for (const method of ["compass", "expressionVotes", "footprintVotes", "shuffledVotes"]) {
    const subset = primary.filter(row => row[3] !== "intact" && row[5] === method);
    const aggregate = report.summary.find(row => row.condition === "cropped" && row.method === method);
    assert.deepEqual([...new Set(subset.map(row => row[0]))].map(id => subset.filter(row => row[0] === id).length), [8, 8, 8]);
    close(mean(subset.map(row => Number(row[9]))), aggregate.agreement);
    close(mean(subset.map(row => Number(row[10]))), aggregate.r);
  }
});
