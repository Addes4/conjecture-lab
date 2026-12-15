import {ramp} from "../viewer.mjs";
import {transform} from "../registration.mjs";
import {identity} from "./poses.mjs";
import {diagnostics, quota, signals} from "./risk.mjs";
import {arms} from "./pathology.mjs";
import {mean} from "./study.mjs";

const $ = id => document.getElementById(id);
const fmt = value => value?.toFixed(3) ?? "—";
const pct = value => `${(value * 100).toFixed(1)}%`;
const spectrum = ["#2f355b", "#6554b3", "#be54bb", "#ff805e", "#ffe294"];
const low = "#4fe1ce";
const high = "#ffb056";

export function auditControls(renderPage) {
  for (const [key, label] of Object.entries(signals)) $("diagnostic").add(new Option(label, key));
  for (const [key, label] of Object.entries(arms)) $("label-source").add(new Option(label, key));
  $("diagnostic").value = "spread";
  for (const id of ["diagnostic", "coverage", "endpoint", "label-source"]) $(id).onchange = renderPage;
}

function chartMap(state, view, paint, config) {
  const {section, points, titles, notes, description} = config;
  const frame = view(section);
  const image = state.images[state.data.sections.indexOf(section)];
  const coordinates = points.map(({spot}) => ({
    x: spot.x * frame.scale + frame.dx, y: spot.y * frame.scale + frame.dy
  }));
  const radius = frame.scale * 76;
  const canvases = [0, 1, 2].map(i => $(`map-${i}`));
  const backdrops = [];
  $("probe-details").textContent = description;
  canvases.forEach((canvas, i) => {
    $(`map-title-${i}`).textContent = titles[i];
    $(`map-note-${i}`).textContent = notes[i];
    canvas.setAttribute("aria-label", titles[i]);
    const ctx = canvas.getContext("2d");
    ctx.fillStyle = "#090b14";
    ctx.fillRect(0, 0, 780, 660);
    paint(ctx, image, section, frame, identity, 0.42);
    points.forEach((point, j) => {
      const {x, y} = coordinates[j];
      ctx.fillStyle = point.colors[i];
      ctx.beginPath();
      ctx.arc(x, y, radius, 0, Math.PI * 2);
      ctx.fill();
      if (i === 2 && point.transition) {
        ctx.lineWidth = 2.5;
        ctx.strokeStyle = "#ffca70";
        ctx.stroke();
      }
    });
    backdrops[i] = ctx.getImageData(0, 0, 780, 660);
    canvas.onpointermove = event => {
      const rect = canvas.getBoundingClientRect();
      const x = (event.clientX - rect.left) * 780 / rect.width;
      const y = (event.clientY - rect.top) * 660 / rect.height;
      const selected = coordinates.findIndex(p => Math.hypot(x - p.x, y - p.y) <= radius + 2);
      highlight(selected);
    };
    canvas.onpointerleave = () => highlight(-1);
  });

  function highlight(index) {
    $("probe-details").textContent = points[index]?.detail ?? description;
    canvases.forEach((canvas, i) => {
      const ctx = canvas.getContext("2d");
      ctx.putImageData(backdrops[i], 0, 0);
      if (index < 0) return;
      const {x, y} = coordinates[index];
      ctx.strokeStyle = "white";
      ctx.lineWidth = 4;
      ctx.beginPath();
      ctx.arc(x, y, radius + 4, 0, Math.PI * 2);
      ctx.stroke();
    });
  }
}

function riskConfig(state) {
  const key = $("diagnostic").value;
  const g = Number($("target-gene").value);
  const coverage = Number($("coverage").value);
  const {fit, frame, records} = state.result;
  const section = state.data.sections[state.middle];
  state.diagnostics ??= records.map(row => diagnostics(fit, transform(frame, row.spot)));
  const rows = records.map((row, index) => ({
    spot: row.spot,
    risk: state.diagnostics[index][g][key],
    error: Math.abs(row.predictions.molecular[g] - row.truth[g])
  }));
  const weights = quota(rows, "risk", coverage);
  const maxError = Math.max(...rows.map(row => row.error)) || 1;
  const maxRisk = Math.max(...rows.map(row => row.risk)) || 1;
  const points = rows.map(({spot, risk, error}, i) => ({
    spot,
    colors: [ramp(spectrum, risk / maxRisk), ramp(spectrum, error / maxError), weights[i] ? low : "#161828b0"],
    detail: `${section.id} · ${spot.id}  /  Risk statistic ${fmt(risk)}  /  Absolute error ${fmt(error)}  /  Retention weight ${pct(weights[i])}`
  }));
  const all = mean(rows.map(row => row.error));
  const kept = mean(rows.map((row, i) => row.error * weights[i])) / coverage;
  return {
    section, points,
    titles: ["Risk before reveal", "Actual absolute error", `Keep ${Math.round(coverage * 100)}% · lowest risk`],
    notes: [`${signals[key]} · dim to bright, 0–${fmt(maxRisk)}.`, `Mean absolute error ${fmt(all)} · brighter spots have larger errors.`,
      `Retained MAE ${fmt(kept)} · teal marks included spots. Fractional weights at ties.`],
    description: `${section.id} · ${state.data.heldOut[g]} · Expression OT. Point at a spot to compare all three views.`
  };
}

function riskTable(state) {
  const {baseline, summary} = state.risk;
  const body = Object.entries(summary).map(([key, values]) => `
    <tr class="${key === $("diagnostic").value ? "accent-row" : ""}">
      <td>${signals[key]}</td><td>${fmt(values.quarter)}</td><td>${fmt(values.half)}</td>
      <td>${fmt(values.threeQuarters)}</td><td>${fmt(values.stratified)}</td><td>${values.wins}/8</td></tr>`).join("");
  return `<article><h2>Which warning signal worked?</h2>
    <p>All 20 hidden planes, 12 genes. Lower mean absolute error (MAE) is better. Keeping all spots gives ${fmt(baseline)}.
    The adjusted test keeps half within each predicted-expression decile. Wins count tumors whose error fell at 50% coverage.</p>
    <div class="table-scroll"><table><thead><tr><th>Risk statistic</th><th>Keep 25%</th><th>Keep 50%</th>
    <th>Keep 75%</th><th>Adjusted 50%</th><th>Wins</th></tr></thead><tbody>${body}</tbody></table></div>
    <p>Rigid and smooth transforms can agree in noisy tissue. Within-plane variation uses the local variance of the gene in both flanks.
    Selection changes which spots are evaluated; it does not improve predictions at discarded spots.</p></article>`;
}

function labelConfig(state) {
  const endpoint = $("endpoint").value;
  const key = $("label-source").value;
  const entry = state.labels[endpoint].cases.find(row => row.case === state.data.case);
  const section = state.data.sections.find(item => item.id === entry.section);
  const spots = new Map(section.cells.map(spot => [spot.id, spot]));
  const scores = entry.rows.map(row => row[key]).sort((a, b) => a - b);
  const points = entry.rows.map(row => {
    const spot = spots.get(row.id);
    const rank = (scores.indexOf(row[key]) + scores.lastIndexOf(row[key]) + 1) / (2 * scores.length);
    return {
      spot, transition: row.transition,
      colors: [row.positive ? high : "#242339ba", ramp(spectrum, rank), row.retained ? low : "#161828aa"],
      detail: `${spot.id}  /  ${spot.pathology}  /  Score percentile ${pct(rank)}  /  ${row.transition ? "Transition" : "Interior"}  /  Retention ${pct(row.retained)}`
    };
  });
  let source = entry.near;
  if (key === "distant") source = entry.far;
  if (key === "measured") source = entry.section;
  const score = entry.scores[key];
  let eligibility = "Included in aggregate.";
  if (!entry.eligible) eligibility = "Excluded: fewer than 10 spots in one class.";
  return {
    section, points,
    titles: [`${entry.section} · Recorded labels`, `${source} · Score ranks`, "Where filtering cuts"],
    notes: [`Orange: ${entry.positives} of ${entry.count} labelled spots marked ${endpoint}. ${eligibility}`,
      `${arms[key]} · AUROC ${fmt(score.auc)} · AP ${fmt(score.ap)}. Bright = higher score.`,
      `Orange rings: label transitions. Teal: lower-variation half of the adjacent multi-gene score, independent of the display choice.`],
    description: `Multi-gene contrast from tumors ${entry.training.join(", ")}. Single-gene control: ${entry.marker}. Hover to inspect a labelled spot.`
  };
}

function labelTable(state) {
  const endpoint = $("endpoint").value;
  const panel = state.labels[endpoint];
  const rows = Object.entries(panel.summary).map(([key, score]) => `
    <tr class="${key === $("label-source").value ? "accent-row" : ""}"><td>${arms[key]}</td>
    <td>${fmt(score.auc)}</td><td>${fmt(score.ap)}</td></tr>`).join("");
  const policies = state.labels.boundaries.map(row => {
    let label = `${row.tile} µm tiles`;
    if (row.tile === null) label = "All spots";
    if (row.tile === 0) label = "Global filter";
    if (row.tile === "contrast") label = "Contrast strata";
    return `<tr><td>${label}</td><td>${fmt(row.mae)}</td><td>${pct(row.boundary)}</td><td>${pct(row.interior)}</td></tr>`;
  }).join("");
  return `<div class="cohort"><article><h2>Leave one tumor out</h2>
      <p>Macro averages over ${panel.eligible} eligible tumors. AUROC measures pair ranking; average precision (AP) depends on prevalence (mean ${pct(panel.prevalence)}). The same-plane reference uses target measurements.</p>
      <div class="table-scroll"><table><thead><tr><th>Source</th><th>AUROC</th><th>AP</th></tr></thead><tbody>${rows}</tbody></table></div>
      <p>These are retrospective regional associations on multi-cell spots. The scores are not diagnostic probabilities.</p></article>
    <article><h2>The price of selecting easier spots</h2>
      <p>Separate audit: predict 12 genes on the annotated plane from its closest neighbor. Keep half by gene variation. Transitions have a differently labelled neighbor within 300 µm.</p>
      <div class="table-scroll"><table><thead><tr><th>Policy</th><th>MAE</th><th>Transition retained</th><th>Interior retained</th></tr></thead><tbody>${policies}</tbody></table></div>
      <p>Contrast strata keep half within each decile of neighboring tissue variation, estimated using the other tumors’ invasive-region labels.</p></article></div>`;
}

export function auditMaps(state, page, view, paint) {
  const risk = page === "risk";
  chartMap(state, view, paint, risk ? riskConfig(state) : labelConfig(state));
  $("audit-aggregate").innerHTML = risk ? riskTable(state) : labelTable(state);
}
