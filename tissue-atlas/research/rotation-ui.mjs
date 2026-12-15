import {transform} from "../registration.mjs";
import {crop, rotationTrial} from "./compass.mjs";
import {evaluateAngle} from "./study.mjs";
import {identity} from "./poses.mjs";
import {transfer, voteFit} from "./votes.mjs";

const $ = id => document.getElementById(id);
const names = {
  geometry: "Geometry OT", upright: "Geometry ±45°", expression: "Expression OT",
  uniform: "Five uniform starts", wrongCompass: "Shuffled compass + OT",
  compass: "Compass alone", guided: "Compass + OT"
};

function display(canvas, moving, reference, pose, scale) {
  const ctx = canvas.getContext("2d");
  ctx.fillStyle = "#0b0c13";
  ctx.fillRect(0, 0, 720, 610);
  if (!pose) return;
  const center = reference?.center ?? moving.center;
  const xy = point => [360 + (point.x - center.x) * scale, 305 + (point.y - center.y) * scale];
  function points(section, model, color) {
    ctx.fillStyle = color;
    for (const point of section.cells) {
      const [x, y] = xy(transform(model, point));
      ctx.beginPath();
      ctx.arc(x, y, 5.2, 0, 2 * Math.PI);
      ctx.fill();
    }
  }
  if (reference) points(reference.section, identity, "#5ae8d4c9");
  points(moving.section, pose, "#ff9a63bf");
  ctx.font = "bold 17px system-ui";
  ctx.textAlign = "center";
  moving.section.landmarks.forEach((landmark, i) => {
    const [x, y] = xy(transform(pose, landmark));
    if (reference) {
      const target = reference.section.landmarks.find(p => p.id === landmark.id);
      const [a, b] = xy(target);
      ctx.lineWidth = 3;
      ctx.strokeStyle = "#f6f2ffbf";
      ctx.beginPath();
      ctx.moveTo(x, y);
      ctx.lineTo(a, b);
      ctx.stroke();
      ctx.fillStyle = "#3ceacf";
      ctx.fillRect(a - 8, b - 8, 16, 16);
    }
    ctx.fillStyle = "#ffad78";
    ctx.beginPath();
    ctx.arc(x, y, 13, 0, 2 * Math.PI);
    ctx.fill();
    ctx.fillStyle = "#130d1d";
    ctx.fillText(i + 1, x, y + 6);
  });
}

function plotScores(geometry, molecular) {
  function line(profile, color) {
    const points = [...profile].sort((a, b) => a.degrees - b.degrees);
    points.push({...points[0], degrees: 360});
    const max = Math.max(...points.map(p => p.score));
    const vertices = points.map(p => `${40 + p.degrees * 2.3},${180 - 130 * p.score / max}`);
    return `<polyline points="${vertices.join(" ")}" stroke="${color}"/>`;
  }
  const ticks = [0, 60, 120, 180, 240, 300, 360].map(degrees => {
    const x = 40 + 2.3 * degrees;
    return `<path d="M${x} 44V180" stroke="#323345"/>
      <text fill="#b0b1c1" x="${x}" y="201" text-anchor="middle">${degrees}°</text>`;
  });
  $("peaks").innerHTML = `<svg viewBox="0 0 910 211" role="img" aria-label="Normalized support over correction angle">
    <text x="40" y="21" fill="#61e6d1">Molecular votes</text><text x="190" y="21" fill="#ff9b75">Geometry only</text>
    <text x="868" y="21" fill="#b0b1c1" text-anchor="end">Correction angle · 10° steps before refinement</text>
    ${ticks.join("")}${line(geometry.profile, "#ff9b75")}${line(molecular.profile, "#61e6d1")}</svg>`;
}

function comparison(report, crops, votes, oblique, cortex) {
  const rotations = Object.entries(names).map(([key, name]) => {
    const gap = report.summary[key];
    const adjacent = report.neighbors[key];
    return `<tr><td>${name}</td><td>${gap.within10}/${gap.tested}</td><td>${adjacent.within10}/${adjacent.tested}</td>
      <td>${gap.reversed + adjacent.reversed}</td><td>${gap.medianDegrees.toFixed(2)}°</td></tr>`;
  });
  const losses = [0.1, 0.2, 0.35].map(fraction => {
    const entries = crops.filter(row => row.fraction === fraction);
    const cells = entries.map(row => `<td>${row.within10} / ${row.n}</td>`).join("");
    const local = votes.find(row => row.fraction === fraction && row.name === "expressionVotes");
    return `<tr><td>${Math.round(fraction * 100)}%</td>${cells}<td>${local.within10} / ${local.n}</td></tr>`;
  });
  const methods = {compass: "Compass OT", footprintVotes: "Geometry votes", shuffledVotes: "Shuffled profiles", expressionVotes: "Molecular votes"};
  const rows = Object.entries(oblique).map(([key, row]) => `
    <tr><td>${methods[key]}</td><td>${row.within10}/${row.total}</td><td>${row.reversed}</td>
    <td>${row.donorMeanRmse.toFixed(1)}</td><td>${row.donorMeanR.toFixed(3)}</td><td>${row.donorMeanMae.toFixed(3)}</td></tr>`);
  const external = Object.entries(methods).map(([key, label]) => {
    const entries = cortex.summary.filter(row => row.method === key);
    const values = entries.map(entry => `<td>${entry.r.toFixed(3)}</td><td>${(100 * entry.agreement).toFixed(1)}%</td>`);
    return `<tr><td>${label}</td>${values.join("")}</tr>`;
  });
  return `<article>
    <h2>A harder check · diagonal cuts and random rotations</h2>
    <p>Remove 35% of spots along four diagonal directions on 28 adjacent pairs. A separate molecular check predicts the retained spots’ 12 excluded genes from the intact plane, without H&E marks. Errors and correlations give each tumor equal weight.</p>
    <div class="table-scroll"><table><thead><tr><th>Method</th><th>≤10°</th><th>&gt;90°</th><th>H&E RMSE · µm</th>
    <th>Held-out r</th><th>MAE</th></tr></thead><tbody>${rows.join("")}</tbody></table></div>
    <p>Shuffling moves whole expression profiles between regions without moving the tissue coordinates. These are simulated losses on eight real tumors, not 112 independent specimens.</p>
    </article><article>
    <h2>External check · Visium cortex</h2>
    <p>Same registration code, a different gene panel. Six pairs from three donors, evaluated intact and with simulated 35% diagonal loss and random rotations. Layer labels were hidden from fitting.</p>
    <div class="table-scroll"><table><thead><tr><th>Method</th><th>Intact r</th><th>Layer agreement</th><th>Cropped r</th><th>Layer agreement</th></tr></thead>
    <tbody>${external.join("")}</tbody></table></div>
    <p>Layer labels used some molecular information in the original study. Omitting both annotation markers still gave 81.2% vs. 60.3% agreement for votes vs. compass after cropping. This checks registration outside the tumor dataset, not tumor biology. <a href="https://doi.org/10.1038/s41593-020-00787-0" target="_blank">Maynard et al. ↗</a></p>
    </article><article>
    <h2>Can gene profiles point the slide in the right direction?</h2>
    <p>For each matching gene, measure the direction toward higher expression. Find the rotation that brings those directions into agreement, then try five transport fits around it. The 12 evaluation genes are excluded.</p>
    <div class="table-scroll"><table>
      <thead><tr><th>Method</th><th>Gap ≤10°</th><th>Adjacent ≤10°</th><th>All &gt;90°</th><th>Gap median error</th></tr></thead>
      <tbody>${rotations.join("")}</tbody></table></div>
    <p>12 input rotations per pair, 20 gap pairs and 28 adjacent pairs from the same 8 tumors. Repeated rotations test coordinate sensitivity, not independent biological replication. A compass that rotates with the input is expected to give nearly identical errors across those rotations.</p>
    </article>
    <article><h2>Stress test · one edge removed</h2>
    <p>Trials within 10° of the H&E reference. Each gap pair was cropped from four sides separately, re-partitioned, and rotated 137°. These results are exploratory, not a calibrated acceptance rule.</p>
    <div class="table-scroll"><table><thead><tr><th>Removed</th><th>Geometry</th><th>Expression OT</th><th>Five uniform</th><th>Compass + OT</th><th>Molecular votes</th></tr></thead>
    <tbody>${losses.join("")}</tbody></table></div></article>`;
}

export function setupRotation(replay, render) {
  for (let angle = 0; angle < 360; angle += 30) {
    $("degrees-input").add(new Option(`${angle}°`, angle));
  }
  $("degrees-input").add(new Option("137° · crop test", 137));
  $("degrees-input").value = 180;
  for (const id of ["degrees-input", "crop-edge", "crop-size"]) $(id).onchange = render;
  $("flip-example").onclick = () => {
    $("degrees-input").value = 180;
    $("crop-size").value = 0;
    replay("D", 4);
  };
  $("crop-example").onclick = () => {
    $("degrees-input").value = 137;
    $("crop-size").value = 0.35;
    $("crop-edge").value = "y+";
    replay("F", 1);
  };
}

export function drawRotation(state) {
  const {nodes, middle, data} = state;
  const reference = nodes[middle - 1];
  const fraction = Number($("crop-size").value);
  $("crop-edge").disabled = !fraction;
  const degrees = Number($("degrees-input").value);
  let source = nodes[middle + 1];
  if (fraction) source = crop(source, $("crop-edge").value, fraction, data);
  const trial = rotationTrial(source, reference, degrees);
  const votes = voteFit(trial.rotated, reference);
  const footprint = voteFit(trial.rotated, reference, true);
  trial.models.vote = votes.model;
  const scale = 173 / Math.max(reference.radius, source.radius);
  display($("rotated-plane"), trial.rotated, null, identity, scale);
  $("rotate-title").textContent = `${source.section.id} → ${reference.section.id} · ${degrees}°`;
  $("pose-caption").textContent = `${source.section.cells.length} moving spots · Direction coherence ${trial.coherence.toFixed(2)}. Not a confidence probability.`;
  function result(key, element) {
    const pose = trial.models[key];
    display($(`${element}-plane`), trial.rotated, reference, pose, scale);
    const score = evaluateAngle(trial.rotated, reference, pose);
    let text = "No supported fit.";
    if (score) text = `${score.angle.toFixed(2)}° angle error · ${score.rmse.toFixed(1)} µm landmark RMSE`;
    $(`${element}-error`).textContent = text;
  }
  result("expression", "default");
  result("guided", "guided");
  result("vote", "vote");
  plotScores(footprint, votes);
  const scores = [trial.models.guided, votes.model].map(model => {
    if (!model) return "—";
    const result = transfer(trial.rotated, reference, model, data);
    return result.r?.toFixed(3) ?? "—";
  });
  $("transfer-score").textContent = `Predicting excluded genes on the moving plane from the reference: compass r = ${scores[0]} · molecular votes r = ${scores[1]}.`;
  $("rotation-tables").innerHTML = comparison(state.rotations, state.crops, state.votes, state.oblique, state.cortex);
}
