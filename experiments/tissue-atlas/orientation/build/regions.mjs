// Use the released partitioner and fit. The certificate independently
// recomputes all kernel scores from the frozen regions in Python.
import {readFileSync} from "node:fs";
import {validate} from "../../data.mjs";
import {prepareStudy} from "../../research/study.mjs";
import {voteFit} from "../../research/votes.mjs";

function reduce(node) {
  return {
    id: node.section.id, radius: node.radius, center: node.center,
    regions: node.regions.map(({x, y, expression, mass}) => ({x, y, expression, mass}))
  };
}

for (const donor of "ABCDEFGH") {
  const path = new URL(`../../research/series/${donor}.json`, import.meta.url);
  const nodes = prepareStudy(validate(JSON.parse(readFileSync(path, "utf8"))));
  for (let j = 1; j < nodes.length; j++) {
    for (const separation of [1, 2]) {
      if (j < separation) continue;
      const moving = nodes[j];
      const fixed = nodes[j - separation];
      const {model, margin} = voteFit(moving, fixed);
      console.log(JSON.stringify({donor, separation, source: reduce(moving), target: reduce(fixed), model, margin}));
    }
  }
}
