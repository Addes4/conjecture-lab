import {validate} from "../data.mjs";
import {transform} from "../registration.mjs";
import {ramp} from "../viewer.mjs";
import {gapExperiment, mean, models, prepareStudy} from "./study.mjs";
import {identity} from "./poses.mjs";
import {auditMaps, auditControls} from "./audit-ui.mjs";
import {drawRotation, setupRotation} from "./rotation-ui.mjs";

const $ = id => document.getElementById(id);
const colors = ["#332c5d", "#8655db", "#e35eae", "#ff9860", "#ffee88"];
const signed = value => `${value > 0 ? "+" : ""}${value.toFixed(5)}`;

async function readJSON(url) {
  const response = await fetch(new URL(url, import.meta.url));
  if (!response.ok) throw new Error(`Cannot load ${url}`);
  return response.json();
}

function view(section) {
  const xs = section.cells.map(p => p.x);
  const ys = section.cells.map(p => p.y);
  const x = Math.min(...xs);
  const y = Math.min(...ys);
  const width = Math.max(...xs) - x;
  const height = Math.max(...ys) - y;
  const scale = Math.min(740 / (width + 440), 620 / (height + 440));
  return {scale, dx: 390 - (x + width / 2) * scale, dy: 330 - (y + height / 2) * scale};
}

function paint(ctx, image, section, frame, pose, alpha) {
  const bounds = section.image;
  ctx.save();
  ctx.globalAlpha = alpha;
  ctx.setTransform(frame.scale, 0, 0, frame.scale, frame.dx, frame.dy);
  ctx.transform(pose.cos, pose.sin, -pose.sin, pose.cos, pose.dx, pose.dy);
  ctx.drawImage(image, bounds.x, bounds.y, bounds.width, bounds.height);
  ctx.restore();
}

function mark(ctx, section, pose, frame, color) {
  ctx.save();
  ctx.strokeStyle = color;
  ctx.fillStyle = "#14141e";
  ctx.lineWidth = 4;
  ctx.font = "bold 18px system-ui";
  ctx.textAlign = "center";
  section.landmarks.forEach((point, i) => {
    const {x, y} = transform(pose, point);
    const left = x * frame.scale + frame.dx;
    const top = y * frame.scale + frame.dy;
    ctx.beginPath();
    ctx.arc(left, top, 16, 0, Math.PI * 2);
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = "#ffffff";
    ctx.fillText(i + 1, left, top + 6);
    ctx.fillStyle = "#14141e";
  });
  ctx.restore();
}

function drawBlend(state) {
  const {data, images, middle, result} = state;
  const left = data.sections[middle - 1];
  const right = data.sections[middle + 1];
  const ctx = $("blend").getContext("2d");
  const frame = view(left);
  const model = $("study-fit").value;
  const ratio = Number($("mix").value) / 100;
  // Histology is a rigid diagnostic. Do not silently stretch an image to
  // approximate the non-linear residual field used by the spot predictor.
  const pose = {...(result.fit.fits[model] ?? result.fit.fits.molecular), warp: null};
  $("source-pair").textContent = `${left.id} + ${right.id} · H&E`;
  $("source-left").textContent = left.id;
  $("source-right").textContent = right.id;
  const degrees = Math.atan2(pose.sin, pose.cos) * 180 / Math.PI;
  $("degrees").textContent = `${degrees.toFixed(1)}° rigid`;
  ctx.fillStyle = "#0b0c13";
  ctx.fillRect(0, 0, 780, 660);
  paint(ctx, images[middle - 1], left, frame, identity, 1);
  paint(ctx, images[middle + 1], right, frame, pose, ratio);
  if ($("marks").checked) {
    if (ratio < 1) mark(ctx, left, identity, frame, "#3ee6cf");
    if (ratio > 0) mark(ctx, right, pose, frame, "#ff956a");
  }
}

function spotMap(state) {
  const {data, result, middle} = state;
  const hidden = data.sections[middle];
  const gene = Number($("target-gene").value);
  const model = $("study-fit").value;
  const frame = view(hidden);
  const spots = result.records.map(({spot, truth, predictions, nearest}) => ({
    x: spot.x * frame.scale + frame.dx, y: spot.y * frame.scale + frame.dy,
    id: spot.id, truth: truth[gene], prediction: predictions[model][gene], nearest,
    error: Math.abs(truth[gene] - predictions[model][gene])
  }));
  return {spots, frame, hidden, gene, model};
}

function reveal(state) {
  const {spots, frame, hidden, gene, model} = state.map;
  const ctx = $("reveal").getContext("2d");
  const mode = $("overlay").value;
  const max = Math.max(...spots.map(p => mode === "error" ? p.error : Math.max(p.truth, p.prediction)));
  const cut = Number($("wipe").value) * 7.8;
  $("probe-title").textContent = `${hidden.id} · ${state.data.heldOut[gene]}`;
  $("score").textContent = `r = ${state.result.metrics[model][gene].r?.toFixed(3) ?? "—"}`;
  $("study-max").textContent = max.toFixed(2);
  $("study-ramp").hidden = mode === "he";
  $("wipe").disabled = mode !== "level";
  ctx.fillStyle = "#0b0c13";
  ctx.fillRect(0, 0, 780, 660);
  paint(ctx, state.images[state.middle], hidden, frame, identity, mode === "he" ? 1 : 0.39);
  if (mode === "he") return;
  for (const spot of spots) {
    let value = spot.x <= cut ? spot.prediction : spot.truth;
    if (mode === "error") value = spot.error;
    ctx.fillStyle = ramp(colors, value / (max || 1));
    ctx.strokeStyle = spot.nearest > 400 ? "white" : "#ffffff42";
    ctx.lineWidth = spot.nearest > 400 ? 3 : 1;
    ctx.beginPath();
    ctx.arc(spot.x, spot.y, frame.scale * 77, 0, 2 * Math.PI);
    ctx.fill();
    ctx.stroke();
  }
  if (mode !== "level") return;
  ctx.strokeStyle = "#f9f8ff";
  ctx.lineWidth = 3;
  ctx.beginPath();
  ctx.moveTo(cut, 0);
  ctx.lineTo(cut, 660);
  ctx.stroke();
  ctx.fillStyle = "#ffffff";
  ctx.beginPath();
  ctx.arc(cut, 330, 22, 0, 2 * Math.PI);
  ctx.fill();
  ctx.fillStyle = "#15141d";
  ctx.font = "bold 25px system-ui";
  ctx.textAlign = "center";
  ctx.fillText("↔", cut, 338);
}

function probe(state, event) {
  const rect = $("reveal").getBoundingClientRect();
  const x = (event.clientX - rect.left) / rect.width;
  const y = (event.clientY - rect.top) / rect.height;
  const tip = $("probe-tip");
  tip.hidden = true;
  if (event.buttons && !$("wipe").disabled) {
    $("wipe").value = 100 * x;
    reveal(state);
    return;
  }
  const {spots, frame} = state.map;
  const spot = spots.find(p => Math.hypot(p.x - 780 * x, p.y - 660 * y) < 95 * frame.scale);
  if (!spot || $("overlay").value === "he") return;
  tip.hidden = false;
  tip.textContent = `${spot.id} · Predicted ${spot.prediction.toFixed(2)} · Measured ${spot.truth.toFixed(2)} · |Error| ${spot.error.toFixed(2)}`;
}

function drawTrial(state) {
  state.map = spotMap(state);
  const {model, gene, spots} = state.map;
  const metrics = state.result.metrics[model];
  drawBlend(state);
  reveal(state);
  const scores = $("gene-scores");
  scores.replaceChildren();
  metrics.forEach(({r}, i) => {
    const button = document.createElement("button");
    button.setAttribute("aria-pressed", i === gene);
    button.innerHTML = `<span>${state.data.heldOut[i]}</span><div class="track"><div></div></div>
      <span>${r?.toFixed(3) ?? "—"}</span>`;
    const bar = button.querySelector(".track div");
    bar.style.width = `${Math.abs(r) * 100}%`;
    if (r < 0) bar.style.background = "#ff856e";
    button.onclick = () => {
      $("target-gene").value = i;
      drawTrial(state);
    };
    scores.append(button);
  });
  const avg = mean(metrics.map(score => score.r).filter(r => r !== null));
  $("trial-stats").textContent = `${spots.length} spots · Mean r ${avg.toFixed(3)} · Selected gene MAE ${metrics[gene].mae.toFixed(3)}`;
  const notes = {
    copy: "Left-only prediction. The right image is shown in its expression OT pose for reference.",
    shift: "Center translation leaves the original section orientations unchanged.",
    geometry: "Geometry alone. Near-symmetry can make a half-turn look plausible.",
    upright: "Post hoc control: reject geometry fits with more than 45° of rotation.",
    molecular: "Expression OT uses 32 matching genes. The 12 prediction targets were excluded from registration.",
    guided: "Compass OT searches around the rotation suggested by signed spatial moments of the 32 matching profiles.",
    smooth: "The H&E overlay shows the rigid component. Predictions include local residual displacements.",
    graph: "The graph reconciles adjacent and skip-pair poses. With only two visible planes it reduces to expression OT.",
    rotated: "Negative control: rotate the prediction field 180°. The H&E overlay shows the original expression OT fit."
  };
  const unsupported = spots.filter(spot => spot.nearest > 400).length;
  let note = `${notes[model]} Expression: log(1 + counts per 10k non-target reads).`;
  const series = state.report.cases.find(row => row.id === state.data.case);
  const shape = series.gaps[state.middle - 1].shapes[model];
  if (shape) note += ` Flank footprint Dice ${shape.overlap.toFixed(3)} · H&E landmark RMSE ${shape.rmse.toFixed(1)} µm.`;
  if (unsupported) note += ` White rings: ${unsupported} probes more than 400 µm from a flank in the expression OT fit.`;
  $("evidence-note").textContent = note;
}

function drawRoute(state) {
  const study = state.report.cases.find(row => row.id === state.data.case);
  const route = study.bridges[$("radius").selectedIndex];
  state.route = route;
  $("trace").disabled = !route.path.length;
  const strip = $("route");
  strip.replaceChildren();
  if (!route.path.length) {
    $("route-result").textContent = "No path spans every section at this radius.";
    return;
  }
  route.path.forEach(({id, score}, i) => {
    const section = state.data.sections[i];
    const spot = section.cells.find(cell => cell.id === id);
    const card = document.createElement("figure");
    const canvas = document.createElement("canvas");
    canvas.width = 390;
    canvas.height = 330;
    const ctx = canvas.getContext("2d");
    const frame = view(section);
    ctx.scale(0.5, 0.5);
    const bounds = section.image;
    ctx.drawImage(state.images[i], bounds.x * frame.scale + frame.dx,
      bounds.y * frame.scale + frame.dy, bounds.width * frame.scale, bounds.height * frame.scale);
    ctx.beginPath();
    ctx.arc(spot.x * frame.scale + frame.dx, spot.y * frame.scale + frame.dy, 32, 0, 2 * Math.PI);
    ctx.lineWidth = 16;
    ctx.strokeStyle = "#11121d";
    ctx.stroke();
    ctx.lineWidth = 9;
    ctx.strokeStyle = score === route.score ? "#ffb453" : "#4affd4";
    ctx.stroke();
    const label = document.createElement("figcaption");
    label.textContent = `${section.id} · ${id} · ${(100 * score).toFixed(1)}%`;
    card.append(canvas, label);
    strip.append(card);
  });
  $("route-result").textContent = `Lowest IGKC percentile along this path: ${(100 * route.score).toFixed(1)}. ${route.atLeast} of ${route.total} distinct section orders had an equally strong or stronger path, counting the observed order.`;
  const body = state.report.cases.map(entry => {
    const cells = entry.bridges.map(bridge => {
      const fraction = bridge.atLeast / bridge.total;
      return `<td style="background:rgba(171,137,255,${0.04 + 0.3 * (1 - fraction)})">${bridge.atLeast} / ${bridge.total}</td>`;
    }).join("");
    return `<tr><td>Tumor ${entry.id}</td>${cells}</tr>`;
  }).join("");
  $("orders").innerHTML = `<h2>Orders with an equally strong or stronger path</h2><p>Each order and its reverse count once. Brighter cells indicate a more order-specific path. With three sections there are just three distinct orders.</p>
    <table><thead><tr><th>Series</th>${study.bridges.map(b => `<th>${b.radius} µm</th>`).join("")}</tr></thead><tbody>${body}</tbody></table>`;
}

function cohort(state, choose) {
  const {summary, cases} = state.report;
  const deltas = $("deltas");
  deltas.replaceChildren();
  for (const row of cases) {
    const delta = row.scores.molecular.r - row.scores.geometry.r;
    const button = document.createElement("button");
    button.innerHTML = `<span>Tumor ${row.id}</span><div class="gain"><i></i></div><span>${signed(delta)}</span>`;
    button.querySelector("i").style.left = `${10 + delta * 1400}%`;
    button.setAttribute("aria-pressed", state.data.case === row.id);
    button.onclick = () => {
      $("case").value = row.id;
      choose();
      $("study").scrollIntoView({behavior: "smooth"});
    };
    deltas.append(button);
  }
  const rows = Object.entries(summary).map(([key, score]) => `
    <tr><td>${models[key]}</td><td>${score.r.toFixed(4)}</td><td>${score.mae.toFixed(3)}</td>
    <td>${score.rmse?.toFixed(1) ?? "—"}</td></tr>`).join("");
  $("cohort-table").innerHTML = `<table><thead><tr><th>Method</th><th>Mean r</th><th>MAE</th><th>H&E RMSE · µm</th></tr></thead>
    <tbody>${rows}</tbody></table>`;
}

const pages = {
  study: ["The missing section", "Hide one section, predict its expression from neighboring tissue, then reveal the measurements."],
  rotation: ["When a slide loses its edge", "Rotate or crop a real tissue section. Compare a molecular compass with local votes for where the tissue belongs."],
  risk: ["Where will prediction fail?", "Rank the risks before revealing the hidden expression. Compare the errors at the spots you keep."],
  labels: ["Can another section recover tissue labels?", "Compare scores from neighboring tissue with the study pathologist’s labels on one plane per tumor."],
  paths: ["Is the path specific to this stack?", "Trace a chain of measured spots, then challenge it with every possible section order."]
};

export function setupStudy(open) {
  const state = {};
  let request = 0;
  let timer;
  for (const id of "ABCDEFGH") $("case").add(new Option(`Tumor ${id}`, id));
  for (const [key, label] of Object.entries(models)) $("study-fit").add(new Option(label, key));
  $("case").value = "D";
  $("study-fit").value = "molecular";

  function renderPage() {
    const page = $("study").dataset.page;
    const audit = page === "risk" || page === "labels";
    $("audit-view").hidden = !audit;
    $("outputs-heading").textContent = page === "study" ? "Across eight tumors" : "Study files";
    $("study-name").textContent = pages[page][0];
    $("study-intro").textContent = pages[page][1];
    for (const button of $("study-pages").children) {
      button.setAttribute("aria-pressed", button.dataset.page === page);
    }
    if (!state.result) return;
    if (audit) auditMaps(state, page, view, paint);
    if (page === "study") drawTrial(state);
    if (page === "paths") drawRoute(state);
    if (page === "rotation") drawRotation(state);
  }

  function setPage(page) {
    $("study").dataset.page = page;
    history.replaceState(null, "", `#${page}`);
    renderPage();
  }

  function experiment() {
    state.middle = Number($("middle").value);
    state.result = gapExperiment(state.nodes, state.middle, state.data);
    state.diagnostics = null;
    renderPage();
  }

  async function choose(initial = 1) {
    const id = $("case").value;
    const version = ++request;
    $("trial").hidden = true;
    $("study-loading").hidden = false;
    $("study-loading").textContent = `Preparing tumor ${id}…`;
    $("open-series").disabled = true;
    try {
      const [report, risk, labels, rotations, crops, votes, oblique, cortex, raw] = await Promise.all([
        state.report || readJSON("report.json"), state.risk || readJSON("risk.json"),
        state.labels || readJSON("pathology.json"), state.rotations || readJSON("rotations.json"),
        state.crops || readJSON("crops.json"), state.votes || readJSON("votes.json"),
        state.oblique || readJSON("oblique.json"), state.cortex || readJSON("cortex.json"), readJSON(`series/${id}.json`)
      ]);
      const data = validate(raw);
      const images = await Promise.all(data.sections.map(async section => {
        const image = new Image();
        image.src = section.image.src;
        await image.decode();
        return image;
      }));
      if (version !== request) return;
      state.data = data;
      Object.assign(state, {report, risk, labels, rotations, crops, votes, oblique, cortex});
      state.images = images;
      state.nodes = prepareStudy(data);
      $("middle").replaceChildren();
      data.sections.slice(1, -1).forEach((section, index) => {
        $("middle").add(new Option(`${section.id} · ${section.z} µm`, index + 1));
      });
      $("middle").value = initial;
      const gene = $("target-gene").value || data.heldOut.indexOf("IGKC");
      $("target-gene").replaceChildren();
      data.heldOut.forEach((label, i) => $("target-gene").add(new Option(label, i)));
      $("target-gene").value = gene;
      experiment();
      cohort(state, choose);
      $("open-series").disabled = false;
      $("trial").hidden = false;
      $("study-loading").hidden = true;
    } catch (error) {
      if (version === request) $("study-loading").textContent = `Study unavailable: ${error.message}`;
    }
  }

  $("open-series").onclick = () => open(state.data, state.images);
  $("trace").onclick = () => open(state.data, state.images, state.route);
  for (const button of $("study-pages").children) button.onclick = () => setPage(button.dataset.page);
  auditControls(renderPage);
  setupRotation((id, gap) => {
    $("case").value = id;
    choose(gap);
  }, renderPage);
  $("case").onchange = () => choose();
  $("middle").onchange = experiment;
  $("radius").onchange = () => drawRoute(state);
  for (const id of ["target-gene", "study-fit", "overlay"]) {
    $(id).onchange = renderPage;
  }
  $("mix").oninput = $("marks").onchange = () => drawBlend(state);
  $("blink").onclick = () => {
    clearTimeout(timer);
    $("mix").value = 0;
    drawBlend(state);
    let step = 0;
    function alternate() {
      step++;
      $("mix").value = step % 2 ? 100 : 0;
      if (step === 6) $("mix").value = 50;
      drawBlend(state);
      if (step < 6) timer = setTimeout(alternate, 480);
    }
    timer = setTimeout(alternate, 480);
  };
  $("wipe").oninput = () => reveal(state);
  $("reveal").onpointermove = event => probe(state, event);
  $("reveal").onpointerdown = event => {
    $("reveal").setPointerCapture(event.pointerId);
    probe(state, event);
  };
  $("reveal").onpointerleave = () => { $("probe-tip").hidden = true; };
  return (page = $("study").dataset.page) => {
    if (page === "loss") {
      setPage("rotation");
      $("crop-example").click();
      history.replaceState(null, "", "#loss");
      return;
    }
    setPage(page);
    if (!state.result) choose(page === "rotation" ? 4 : 1);
  };
}
