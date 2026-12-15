import {readFileSync, writeFileSync} from "node:fs";
import {validate} from "../data.mjs";
import {gapExperiment, prepareStudy} from "./study.mjs";

const file = name => new URL(name, import.meta.url);
const load = name => JSON.parse(readFileSync(file(name), "utf8"));
const data = validate(load("series/D.json"));
const {records} = gapExperiment(prepareStudy(data), 1, data);
const gene = data.heldOut.indexOf("IGKC");
const values = ["case,section,spot,x,y,measured,geometry,expression,upright"];
for (const {spot, truth, predictions} of records) {
  values.push(["D", "D2", spot.id, spot.x, spot.y, truth[gene], predictions.geometry[gene],
    predictions.molecular[gene], predictions.upright[gene]].join(","));
}
writeFileSync(file("D2-IGKC.csv"), values.join("\n") + "\n");

const report = load("pathology.json");
const rows = ["case,section,spot,x,y,positive,adjacent_contrast,adjacent_IGKC"];
for (const study of report["immune infiltrate"].cases) {
  for (const spot of study.rows) {
    rows.push([study.case, study.section, spot.id, spot.x, spot.y, Number(spot.positive), spot.adjacent, spot.single].join(","));
  }
}
writeFileSync(file("immune-spots.csv"), rows.join("\n") + "\n");
