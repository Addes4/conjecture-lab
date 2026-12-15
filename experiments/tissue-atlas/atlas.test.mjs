import test from "node:test";
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {gzipSync} from "node:zlib";
import {demo, validate} from "./data.mjs";
import {prepare, defaults, register} from "./registration.mjs";
import {evaluate, methods, simulate} from "./benchmark.mjs";

const data = demo();
const types = [...new Set(data.sections[0].cells.map(cell => cell.type))];
const target = prepare(data.sections[0], data, types);

test("all estimators recover a known rotation and translation without using identities", () => {
  const pair = simulate(target, "none", data, types);
  for (const method of methods) {
    const result = evaluate([pair], {...defaults, method}, data);
    assert.equal(result.observations, target.section.cells.length);
    assert.ok(result.rmse < 0.1);
    assert.ok(result.correlation > 0.99);
  }
});

test("loss leaves intact-side regions unmatched, while others share mass", () => {
  const pair = simulate(target, "loss", data, types);
  const result = evaluate([pair], defaults, data);
  assert.ok(result.targetCoverage < 95);
  assert.ok(result.targetCoverage > 65);
  assert.ok(result.rmse < 30);
  const {plan} = register(pair.source, target);
  assert.ok(plan.some(row => row.links.length > 1));
  for (const row of plan) {
    const sum = row.links.reduce((total, link) => total + link.weight, 0);
    assert.ok(Math.abs(sum - row.mass) < 1e-10);
  }
});

test("held-out genes and landmark changes affect evaluation, never the fit", () => {
  const raw = structuredClone(data.sections[1]);
  const source = prepare(raw, data, types);
  const fit = register(source, target);
  const before = evaluate([{source, target}], defaults, data);
  for (const cell of raw.cells) cell.expression[data.genes.indexOf("KRT19")] = 0;
  raw.landmarks = [];
  const altered = prepare(raw, data, types);
  assert.deepEqual(register(altered, target), fit);
  const after = evaluate([{source: altered, target}], defaults, data);
  assert.ok(before.correlation > 0 && before.rmse > 0);
  assert.equal(after.correlation, null);
  assert.equal(after.rmse, null);
});

test("smooth registration can improve recovery on the sinusoidal warp fixture", () => {
  const pair = simulate(target, "warp", data, types);
  const rigid = evaluate([pair], defaults, data);
  const smooth = evaluate([pair], {...defaults, smooth: true}, data);
  assert.ok(smooth.rmse < rigid.rmse);
});

test("import rejects ambiguous spacing and missing gene measurements", () => {
  const section = data.sections[0];
  const copy = {...section, id: "extra"};
  const invalid = {...data, sections: [section, copy]};
  assert.throws(() => validate(invalid), /increasing z/);
  copy.z = 10;
  copy.cells = copy.cells.slice(0, 10);
  copy.cells[0] = {...copy.cells[0], expression: []};
  assert.throws(() => validate(invalid), /per gene/);
});

test("Xenium converter joins by barcode, respects gene order and optional annotations", () => {
  const folder = mkdtempSync(join(tmpdir(), "atlas-"));
  try {
    const matrix = join(folder, "cell_feature_matrix");
    mkdirSync(matrix);
    const numbers = Array.from({length: 9}, (_, i) => i + 1);
    const coordinates = numbers.map(i => `C${i},${i},${i * i}`);
    writeFileSync(join(folder, "cells.csv.gz"), gzipSync(`cell_id,x_centroid,y_centroid\n${coordinates.join("\n")}`));
    writeFileSync(join(folder, "labels.csv"), "cell_id,type\nC9,Stromal\n");
    writeFileSync(join(matrix, "barcodes.tsv"), numbers.map(i => `C${10 - i}`).join("\n"));
    writeFileSync(join(matrix, "features.tsv"), "a\tA\nb\tB\nc\tC\n");
    writeFileSync(join(matrix, "matrix.mtx.gz"), gzipSync(
      "%%MatrixMarket matrix coordinate integer general\n% test\n3 9 3\n1 1 7\n2 1 4\n3 2 5\n"));
    const manifest = {
      name: "Fixture", genes: ["C", "A"], heldOut: ["C"],
      sections: [
        {id: "first", folder: ".", annotations: "labels.csv", z: 0, bounds: [2, 0, 9, 90]},
        {id: "second", folder: ".", z: 25}
      ]
    };
    writeFileSync(join(folder, "manifest.json"), JSON.stringify(manifest));
    const script = new URL("xenium.py", import.meta.url);
    execFileSync("python3", [decodeURIComponent(script.pathname), "manifest.json", "atlas.json"], {cwd: folder});
    const atlas = validate(JSON.parse(readFileSync(join(folder, "atlas.json"), "utf8")));
    const cells = atlas.sections[0].cells;
    assert.equal(cells.length, 8);
    assert.deepEqual(cells.at(-1).expression, [0, 7]);
    assert.deepEqual(cells.at(-2).expression, [5, 0]);
    assert.equal(cells.at(-1).type, "Stromal");
    assert.equal(atlas.sections[1].cells.at(-1).type, "Unannotated");
  } finally {
    rmSync(folder, {force: true, recursive: true});
  }
});
