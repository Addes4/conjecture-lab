import {icon} from "./icons.mjs";
import {demo, validate} from "./data.mjs";
import {prepare, defaults, alignStack, incidentLinks, register, evidenceAt} from "./registration.mjs";
import {Viewer, buildCloud, populationColor, stylePoints, thumbnail} from "./viewer.mjs";
import {evaluate, features, methods, renderTable, simulate} from "./benchmark.mjs";
import {setupStudy} from "./research/lab.mjs";
import {bestFit} from "./research/poses.mjs";
import {guidedFit} from "./research/compass.mjs";
import {voteFit} from "./research/votes.mjs";

const $ = id => document.getElementById(id);
const number = value => value.toLocaleString("en-US", {maximumFractionDigits: 2});
const unit = () => state.data.unit === "spot" ? "spots" : "cells";
const press = (id, value) => $(id).setAttribute("aria-pressed", String(value));
const state = {single: null, selected: null, hidden: new Set()};
const viewer = new Viewer($("scene"), state, inspect);
const initializations = {axes: "Principal axes", centers: "Centers only", flip: "Axes + 180°"};
const penalties = {"0.1": "Light · 0.1", "1.0": "Medium · 1", "10.0": "Strong · 10"};

function choices(id, options, value) {
  $(id).replaceChildren();
  for (const [key, label] of Object.entries(options)) $(id).add(new Option(label, key));
  $(id).value = value;
}

function textElement(tag, text, className = "") {
  const element = document.createElement(tag);
  element.className = className;
  element.textContent = text;
  return element;
}

function notify(text) {
  $("status").textContent = text;
  clearTimeout(notify.timeout);
  notify.timeout = setTimeout(() => { $("status").textContent = ""; }, 3000);
}

function showSummary() {
  const {data, single, volume, counts} = state;
  const sections = data.sections;
  const step = sections[1].z - sections[0].z;
  const uniform = sections.every((section, i) => Math.abs(section.z - sections[0].z - step * i) < 1e-6);
  let spacing = `${number(step)} µm spacing`;
  if (!uniform) spacing = `${number(sections.at(-1).z - sections[0].z)} µm depth`;
  const total = [...counts.values()].reduce((sum, count) => sum + count, 0);
  let details = [`${sections.length} sections`, `${number(total)} ${unit()}`, spacing];
  if (single !== null) {
    const section = sections[single];
    details = [section.id, `${number(section.cells.length)} ${unit()}`, `z = ${number(section.z)} µm`];
  } else if (volume) details[0] = "Interpolated volume";
  $("summary").replaceChildren(...details.map(text => textElement("span", text)));
  $("trace-label")?.remove();
  if (state.route) {
    const button = textElement("button", `IGKC path · ${state.route.radius} µm links  ×`);
    button.id = "trace-label";
    button.title = "Clear through-plane path";
    button.onclick = () => {
      state.route = null;
      showSummary();
      viewer.draw();
    };
    $("summary").after(button);
  }
}

function updateLegend() {
  $("legend").replaceChildren();
  const counts = new Map(state.counts);
  if (state.single !== null) {
    counts.clear();
    for (const cell of state.data.sections[state.single].cells) {
      counts.set(cell.type, (counts.get(cell.type) || 0) + 1);
    }
  }
  for (const [type, color] of state.colors) {
    const button = textElement("button", "", "population");
    const visible = !state.hidden.has(type);
    button.setAttribute("aria-pressed", visible);
    button.title = `${type} · Shift-click to isolate`;
    const dot = textElement("span", "", "dot");
    dot.style.background = color;
    if (state.gene >= 0 || state.uncertainty) dot.style.background = "#9093a4";
    button.append(dot, textElement("span", type, "label"), textElement("span", number(counts.get(type) || 0), "count"));
    button.insertAdjacentHTML("beforeend", icon(visible ? "eye" : "hidden"));
    button.onclick = event => {
      if (event.shiftKey) {
        state.hidden = new Set(state.types.filter(name => name !== type));
      } else if (visible) {
        state.hidden.add(type);
      } else state.hidden.delete(type);
      state.selected = null;
      colorize();
    };
    $("legend").append(button);
  }
}

function thumbnails() {
  if ($("workspace").hidden) return;
  [...$("strip").children].forEach((button, i) => {
    button.setAttribute("aria-pressed", state.single === i);
    thumbnail(button.firstChild, state.cloud.layers[i], state.cloud);
  });
}

function makeStrip() {
  $("strip").replaceChildren();
  $("section-count").textContent = state.data.sections.length;
  state.data.sections.forEach(({id, z}, i) => {
    const button = textElement("button", "", "thumb");
    button.title = `${id} · z = ${number(z)} µm`;
    button.append(document.createElement("canvas"), textElement("span", id));
    button.onclick = () => showSection(state.single === i ? null : i);
    $("strip").append(button);
  });
}

function observations(source, group, gene) {
  dialog("Region observations", `<p id="description"></p><div id="observations">
    <table><thead><tr></tr></thead><tbody></tbody></table></div>`);
  const {section} = source;
  $("description").textContent = `${section.id} · ${group.indices.length} ${unit()} · Native coordinates in µm, before display filters`;
  const headers = ["ID or row", "Type", "x", "y", "Weight"];
  if (state.data.unit === "spot") headers.push("Pathology");
  const geneName = state.data.genes[gene];
  if (geneName) headers.push(geneName);
  const head = $("observations").querySelector("tr");
  for (const header of headers) head.append(textElement("th", header));
  const body = $("observations").querySelector("tbody");
  for (const index of group.indices) {
    const cell = section.cells[index];
    const row = document.createElement("tr");
    const values = [cell.id ?? `#${index + 1}`, cell.type, number(cell.x), number(cell.y), cell.weight];
    if (state.data.unit === "spot") values.push(cell.pathology ?? "—");
    if (geneName) values.push(cell.expression[gene]);
    for (const value of values) row.append(textElement("td", value));
    body.append(row);
  }
}

function inspect(hit) {
  state.selected = hit;
  viewer.draw();
  const info = $("info");
  info.hidden = !hit;
  if (!hit) return;
  const {section, region} = hit;
  const source = state.prepared[section];
  const group = source.regions[region];
  const center = state.cloud.layers[section].centers[region];
  const links = incidentLinks(state.stack, section, region);
  info.innerHTML = `<div class="row between"><strong></strong>
    <button class="icon" aria-label="Close region">${icon("close")}</button></div>`;
  info.querySelector("strong").textContent = `${source.section.id} · Region ${region + 1}`;
  info.querySelector("button").onclick = () => inspect(null);
  const gene = state.gene >= 0 ? state.gene : 0;
  info.append(textElement("p", `${group.indices.length} ${unit()} · x ${number(group.x)}, y ${number(group.y)} µm (native)`));
  if (state.data.genes.length) {
    info.append(textElement("div", `Mean ${state.data.genes[gene]}: ${number(group.means[gene])}`));
  }
  const view = textElement("button", "View observations →", "link");
  view.onclick = () => observations(source, group, gene);
  info.append(view);
  if (!$("uncertainty").disabled) {
    info.append(textElement("div", `Model disagreement: ${number(center.shift)} µm`));
    info.append(textElement("p", state.comparison));
  }
  info.append(textElement("strong", links.length ? "Strongest regional links" : "Unmatched region"));
  const total = links.reduce((sum, link) => sum + link.weight, 0);
  for (const link of links.slice(0, 4)) {
    const target = state.prepared[link.section];
    const cells = target.regions[link.index].indices.length;
    const label = `${target.section.id} · R${link.index + 1} · ${cells} ${unit()}`;
    const button = textElement("button", label, "link");
    button.append(textElement("span", `${(100 * link.weight / total).toFixed(1)}%`));
    button.onclick = () => {
      showSection(link.section);
      inspect({section: link.section, region: link.index});
    };
    info.append(button);
  }
  if (links.length) info.append(textElement("p", "Share of linked mass across adjacent sections. Click a link to inspect."));
}

function colorize() {
  state.uncertainty = $("uncertainty").checked;
  state.gene = $("color").value === "gene" ? Number($("gene").value) : -1;
  $("gene-control").hidden = state.gene < 0 || state.uncertainty;
  $("uncertainty-key").hidden = !state.uncertainty;
  $("color").disabled = state.uncertainty;
  const scale = state.data.case && state.data.unit === "spot" ? "log per 10k" : "log scale";
  $("maximum").textContent = `${number(stylePoints(state))} · ${scale}`;
  $("max-shift").textContent = `${number(state.cloud.maxShift)} µm`;
  $("comparison").textContent = state.comparison;
  updateLegend();
  thumbnails();
  inspect(state.selected);
}

function showSection(index, volume = false) {
  state.single = index;
  state.volume = volume;
  press("stack", !volume);
  press("volume", volume);
  press("all", index === null);
  $("spacing").disabled = index !== null;
  if (index !== null) {
    $("strip").children[index].scrollIntoView({block: "nearest", inline: "nearest"});
  }
  showSummary();
  updateLegend();
  thumbnails();
  inspect(null);
  viewer.reset();
}

function stepSection(direction) {
  const count = state.data.sections.length;
  let index = state.single;
  if (index === null) index = direction === 1 ? -1 : 0;
  showSection((index + direction + count) % count);
}

function fitStack() {
  if (state.route) {
    state.route = null;
    showSummary();
  }
  const options = state.options;
  const other = {...options, smooth: !options.smooth};
  const voting = options.method === "Regional votes";
  if (voting) {
    state.stack = [null];
    state.alternative = [null];
    for (let i = 1; i < state.prepared.length; i++) {
      const source = state.prepared[i];
      const target = state.prepared[i - 1];
      const vote = voteFit(source, target);
      const reference = voteFit(source, target, true);
      state.stack.push(evidenceAt(source, target, vote.model, "expression"));
      state.alternative.push(evidenceAt(source, target, reference.model, "geometry"));
    }
  } else if (options.init === "auto" || options.init === "guided") {
    state.stack = [null];
    state.alternative = [null];
    for (let i = 1; i < state.prepared.length; i++) {
      const source = state.prepared[i];
      const target = state.prepared[i - 1];
      let rigid;
      let start;
      if (options.init === "guided") {
        rigid = guidedFit(source, target, undefined, {...options, smooth: false});
        if (!rigid) {
          notify("No molecular direction. Using multi-start registration.");
          options.init = "auto";
          fitStack();
          return;
        }
        start = {init: "angle", angle: rigid.angle};
      } else {
        rigid = bestFit(source, target, options.features, false, options.method, true);
        start = {init: rigid.init || "axes"};
      }
      const smooth = register(source, target, {...options, ...start, smooth: true});
      state.stack.push(options.smooth ? smooth : rigid);
      state.alternative.push(options.smooth ? rigid : smooth);
    }
  } else {
    state.stack = alignStack(state.prepared, options);
    state.alternative = alignStack(state.prepared, other);
  }
  state.comparison = `Displacement between ${options.method} rigid and smooth fits in the first section’s frame.`;
  if (voting) state.comparison = "Displacement between molecular and geometry-only voting in the first section’s frame.";
  state.cloud = buildCloud(state.prepared, state.stack, state.alternative);
  const failed = [state.stack, state.alternative].some(stack => stack.some(pair => pair && !pair.valid));
  $("warning").hidden = !failed;
  $("warning").textContent = "Insufficient matches in at least one fit. Alignment is provisional; uncertainty unavailable.";
  $("uncertainty").disabled = failed;
  if (failed) $("uncertainty").checked = false;
  $("image").disabled = options.smooth;
  if (options.smooth) $("image").checked = false;
  $("image-row").firstChild.textContent = options.smooth ? "Histology (rigid only)" : "Histology underlay";
  state.image = $("image").checked && !options.smooth;
  $("method").value = `${options.method}-${options.smooth}`;
  colorize();
}

function control(id) {
  const input = $(id);
  const value = Number(input.value);
  const percent = 100 * (value - input.min) / (input.max - input.min);
  input.style.background = `linear-gradient(90deg, var(--active) ${percent}%, #393b48 ${percent}%)`;
  $(`${id}-value`).textContent = `${value.toFixed(1)}×`;
  state[id] = value;
  viewer.draw();
}

function reset() {
  state.options = {...defaults};
  if (state.data.case && state.data.unit === "spot") {
    state.options.init = "auto";
    state.options.features = "expression";
  }
  state.hidden.clear();
  state.single = state.selected = null;
  state.image = false;
  $("uncertainty").checked = $("image").checked = false;
  const spots = state.data.case && state.data.unit === "spot";
  $("color").value = spots && state.data.genes.length ? "gene" : "type";
  $("gene").selectedIndex = Math.max(0, state.data.genes.indexOf(spots ? "ERBB2" : ""));
  $("spacing").max = spots ? 80 : 6;
  for (const id of ["spacing", "size"]) {
    $(id).value = $(id).defaultValue;
    if (spots && id === "spacing") $(id).value = state.data.sections.length === 3 ? 66 : 16;
    control(id);
  }
  setPan(false);
  fitStack();
  showSection(null);
}

function load(data, images = []) {
  const synthetic = data.synthetic === true;
  const counts = new Map();
  for (const section of data.sections) {
    for (const {type} of section.cells) counts.set(type, (counts.get(type) || 0) + 1);
  }
  const types = [...counts.keys()].sort((a, b) => counts.get(b) - counts.get(a));
  const colors = new Map(types.map((type, i) => [type, populationColor(i)]));
  const prepared = data.sections.map(section => prepare(section, data, types));
  Object.assign(state, {data, synthetic, images, counts, types, colors, prepared});
  $("name").textContent = data.name;
  $("tag").textContent = synthetic ? "Synthetic" : "Imported";
  if (data.case && data.unit === "spot") $("tag").textContent = "HER2ST";
  $("image-row").hidden = !images.some(Boolean);
  $("color").options[1].disabled = !data.genes.length;
  $("method").lastElementChild.disabled = !data.genes.some(gene => !data.heldOut.includes(gene));
  choices("gene", data.genes, 0);
  choices("sample", data.sections.map(section => section.id), 0);
  makeStrip();
  reset();
  clearBenchmark();
}

function dialog(title, body) {
  $("dialog-title").textContent = title;
  $("content").innerHTML = body;
  $("dialog").showModal();
}

function importData() {
  dialog("Import sections", `
    <p>Select a Tissue Atlas JSON file with an ordered <strong>sections</strong> array.
    Each section needs an id, z position (µm) and cells with x, y (µm) and an expression array in gene order.</p>
    <p>Optional: cell types, weights, held-out genes, shared landmarks and embedded histology. Files are processed locally.</p>
    <input type="file" id="file" accept=".json,application/json" aria-label="Section file">
    <p id="error" role="alert"></p>
    <button class="bordered" id="example">Download example JSON</button>
    <button class="primary" id="demo">Load synthetic dataset</button>`);
  $("example").onclick = () => {
    const example = demo();
    example.sections = example.sections.slice(0, 2);
    for (const section of example.sections) section.cells = section.cells.slice(0, 120);
    saveJSON("example", example);
  };
  $("demo").onclick = () => {
    load(demo());
    $("dialog").close();
    navigate(false);
  };
  const input = $("file");
  input.onchange = async () => {
    const file = input.files[0];
    if (!file) return;
    input.disabled = true;
    const error = $("error");
    error.textContent = "Reading sections…";
    try {
      if (file.size > 64 * 1024 * 1024) throw new Error("Please use a subset smaller than 64 MB.");
      const data = validate(JSON.parse(await file.text()));
      const images = await Promise.all(data.sections.map(async section => {
        if (!section.image) return null;
        const image = new Image();
        image.src = section.image.src;
        await image.decode();
        return image;
      }));
      if (!input.isConnected || !$("dialog").open) return;
      load(data, images);
      $("dialog").close();
      navigate(false);
    } catch (problem) {
      error.textContent = `Import failed: ${problem.message}`;
      input.disabled = false;
      input.value = "";
    }
  };
}

function configure() {
  if (state.options.method === "Regional votes") {
    dialog("Regional voting", `<p>Every regional pair votes for a translation at each tested rotation. Votes are weighted by the similarity of the matching gene profiles. The strongest direction and a rival are refined locally.</p>
      <p>Unbalanced transport estimates support at the chosen pose. The uncertainty map compares molecular versus geometry-only votes. Switch to Huber, RANSAC or least squares to configure other matching costs or smooth fits.</p>`);
    return;
  }
  dialog("Registration settings", `
    <p>Fit each section to its predecessor with unbalanced transport between weighted regions.</p>
    <label>Matching cost<select id="features"></select></label>
    <label>Initialization<select id="init"></select></label>
    <label>Smooth deformation penalty<select id="penalty"></select></label>
    <p id="holdout"></p>
    <button class="primary" id="apply">Apply settings</button>`);
  const {options, data} = state;
  choices("features", features, options.features);
  const starts = {...initializations, auto: "Multi-start · highest mass"};
  if (data.genes.some(gene => !data.heldOut.includes(gene))) starts.guided = "Molecular compass · 5 starts";
  choices("init", starts, options.init);
  $("init").onchange = () => {
    $("features").disabled = $("init").value === "guided";
    if ($("features").disabled) $("features").value = "expression";
  };
  $("init").onchange();
  choices("penalty", penalties, options.penalty.toFixed(1));
  $("holdout").textContent = `Excluded genes: ${data.heldOut.join(", ") || "none"}. Missing annotations contribute no type cost.`;
  $("apply").onclick = () => {
    options.features = $("features").value;
    options.init = $("init").value;
    options.penalty = Number($("penalty").value);
    $("dialog").close();
    fitStack();
    notify("Registration updated");
  };
}

function help() {
  dialog("Viewer guide", `
    <p><strong>Navigate.</strong> Drag to orbit, Shift-drag to pan and scroll to zoom. Use ← and → to step through sections. Escape clears a selection or leaves expanded view.</p>
    <p><strong>Explore.</strong> Click a section for a top view. Click a population to toggle it, or Shift-click to isolate it. Click a point to inspect regional links.</p>
    <p><strong>Sections</strong> shows observed locations after registration. Spacing exaggerates depth. <strong>Volume</strong> samples interpolated regions between supported planes. These are predictions, not observed cells.</p>
    <p><strong>Uncertainty</strong> shows sensitivity to rigid versus smooth alignment, or to molecular versus shape-only regional voting. It is not a confidence probability. The first plane is fixed.</p>
    <p>Use <strong>Benchmark</strong> on the current dataset. The initial example is simulated. <strong>HER2 study</strong> opens 36 real sections from eight tumors with measured multi-cell spots and histology.</p>`);
}

function save(name, blob) {
  const link = document.createElement("a");
  link.href = URL.createObjectURL(blob);
  link.download = `tissue-atlas-${name}`;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 2000);
}

function saveJSON(name, data) {
  save(`${name}.json`, new Blob([JSON.stringify(data)], {type: "application/json"}));
}

function exportRegistration() {
  const {data, synthetic, cloud, options, stack, alternative, prepared} = state;
  const sections = data.sections.map(({id, z}, i) => ({
    id, z, pairToPrevious: stack[i], alternativeToPrevious: alternative[i],
    regions: prepared[i].regions.map((region, j) => ({
      ...region, registered: cloud.layers[i].centers[j]
    })),
    registeredCells: cloud.layers[i].points.map(({x, y, region}) => ({x, y, region}))
  }));
  saveJSON("registration", {name: data.name, synthetic, units: "µm", options, types: state.types,
    genes: data.genes, heldOut: data.heldOut, sections});
}

let results = [];
let revision = 0;
function clearBenchmark() {
  revision++;
  results = [];
  const simulation = $("test").value === "synthetic";
  for (const label of document.querySelectorAll(".simulation")) label.hidden = !simulation;
  $("experiment-summary").textContent = `${state.data.name} · ${$("tag").textContent} · ${state.data.sections.length} sections · Held out: ${state.data.heldOut.join(", ") || "none"}`;
  $("protocol").textContent = simulation
    ? "Rotate the source 17°, translate by (0.21, −0.12) times its RMS radius and apply the selected perturbation. Recover the original coordinates of all retained observations."
    : "Register each neighboring pair. Shared landmark IDs and held-out gene values are used for evaluation only.";
  $("results").innerHTML = "<p>Run the benchmark to compare rigid and smooth registration.</p>";
  $("definitions").textContent = "RMSE is root mean square position error. Source / target shows the fraction of regions on each side with retained links. Held-out r averages per-gene Pearson correlations of observed and transported regional means. Dashes indicate unavailable metrics. Pairs shows successful fits; errors exclude failed pairs.";
  $("csv").disabled = true;
  $("run").disabled = false;
}

async function runBenchmark() {
  clearBenchmark();
  const version = revision;
  const {prepared, data, types} = state;
  const simulation = $("test").value === "synthetic";
  $("run").disabled = true;
  try {
    let pairs = prepared.slice(1).map((source, i) => ({source, target: prepared[i]}));
    if (simulation) {
      const source = prepared[Number($("sample").value)];
      pairs = [simulate(source, $("damage").value, data, types)];
    }
    const init = $("start").value;
    const penalty = Number($("regularization").value);
    const modes = ["geometry"];
    if (data.genes.some(gene => !data.heldOut.includes(gene))) modes.push("expression");
    if (types.some(type => type !== "Unannotated")) modes.push("combined");
    for (const method of methods) {
      for (const smooth of [false, true]) {
        for (const mode of modes) {
          $("results").innerHTML = `<p>Evaluating ${results.length + 1} of ${methods.length * modes.length * 2}…</p>`;
          await new Promise(resolve => setTimeout(resolve, 10));
          if (version !== revision) return;
          const result = evaluate(pairs, {method, smooth, features: mode, init, penalty}, data);
          results.push({test: $("test").value, sectionIndex: simulation ? $("sample").value : "",
            damage: simulation ? $("damage").value : "", init, penalty, ...result});
        }
      }
    }
    $("results").innerHTML = renderTable(results, simulation, data.unit === "spot" ? "Spots" : "Cells");
    $("csv").disabled = false;
  } catch (error) {
    $("results").textContent = error.message;
  }
  $("run").disabled = false;
}

function navigate(benchmark, study = false) {
  const explorer = !study && !benchmark;
  $("workspace").hidden = !explorer;
  $("study").hidden = !study;
  $("experiments").hidden = !benchmark;
  $("benchmark").classList.toggle("active", benchmark);
  $("study-nav").classList.toggle("active", study);
  $("explore").classList.toggle("active", explorer);
  $("png").disabled = !explorer;
  $("export").hidden = study;
  if (!study && location.hash) history.replaceState(null, "", location.pathname + location.search);
  document.title = `Tissue Atlas · ${document.querySelector("nav .active").textContent}`;
  window.scrollTo(0, 0);
  if (explorer) {
    thumbnails();
    viewer.draw();
  }
}

function setPan(pan) {
  viewer.pan = pan;
  press("rotate", !pan);
  press("pan", pan);
}

function bind() {
  $("help").onclick = help;
  $("import").onclick = importData;
  $("close").onclick = () => $("dialog").close();
  $("explore").onclick = () => navigate(false);
  const startStudy = setupStudy((data, images, route) => {
    load(data, images);
    if (route) {
      state.route = route;
      $("gene").value = data.genes.indexOf("IGKC");
      colorize();
      showSummary();
    }
    navigate(false);
  });
  function openStudy(page) {
    navigate(false, true);
    startStudy(page);
  }
  $("study-nav").onclick = () => openStudy();
  function deepLink() {
    const page = location.hash.slice(1);
    if (["study", "risk", "labels", "paths", "rotation", "loss"].includes(page)) openStudy(page);
  }
  window.onhashchange = deepLink;
  deepLink();
  $("benchmark").onclick = () => navigate(true);
  $("run").onclick = runBenchmark;
  $("csv").onclick = () => {
    const lines = [Object.keys(results[0]), ...results.map(row => Object.values(row))];
    save("benchmark.csv", new Blob([lines.map(line => line.join(",")).join("\n")], {type: "text/csv"}));
  };
  choices("start", initializations, defaults.init);
  choices("regularization", penalties, "1.0");
  for (const select of document.querySelectorAll(".panel select")) select.onchange = clearBenchmark;
  for (const id of ["color", "gene", "uncertainty"]) $(id).onchange = colorize;
  for (const id of ["spacing", "size"]) $(id).oninput = () => control(id);
  $("image").onchange = () => {
    state.image = $("image").checked;
    viewer.draw();
  };
  $("rotate").onclick = () => setPan(false);
  $("pan").onclick = () => setPan(true);
  $("more").onclick = () => viewer.setZoom(viewer.zoom * 1.2);
  $("less").onclick = () => viewer.setZoom(viewer.zoom / 1.2);
  $("zoom").onclick = () => viewer.setZoom(1);
  $("reset").onclick = () => viewer.reset();
  $("expand").onclick = () => $("workspace").classList.toggle("expanded");
  $("all").onclick = $("stack").onclick = () => showSection(null);
  $("volume").onclick = () => showSection(null, true);
  $("previous").onclick = () => stepSection(-1);
  $("next").onclick = () => stepSection(1);
  $("restore").onclick = reset;
  $("configure").onclick = configure;
  for (const method of methods) {
    $("method").add(new Option(`${method} · Rigid`, `${method}-false`));
    $("method").add(new Option(`${method} · Smooth`, `${method}-true`));
  }
  $("method").add(new Option("Regional votes · Rigid", "Regional votes-false"));
  $("method").onchange = () => {
    const [method, smooth] = $("method").value.split("-");
    if (method === "Regional votes") {
      state.options.features = "expression";
      state.options.init = "auto";
    }
    state.options.method = method;
    state.options.smooth = smooth === "true";
    fitStack();
  };
  $("png").onclick = () => $("scene").toBlob(blob => save("view.png", blob));
  $("json").onclick = exportRegistration;
  $("source").onclick = () => saveJSON("source", state.data);
  $("exports").onclick = () => $("exports").hidePopover();
  window.addEventListener("keydown", event => {
    if ($("dialog").open || $("workspace").hidden || event.target.matches("input,select")) return;
    if (event.key === "ArrowRight") stepSection(1);
    if (event.key === "ArrowLeft") stepSection(-1);
    if (event.key === "Escape") {
      if (state.selected) inspect(null);
      else $("workspace").classList.remove("expanded");
    }
  });
  new ResizeObserver(() => {
    viewer.draw();
    thumbnails();
  }).observe($("stage"));
}

bind();
load(demo());
