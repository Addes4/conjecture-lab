const byId = id => document.getElementById(id);
const colors = ["#6251e8", "#009d87"];
const tasks = {
  training: "Training", batch: "Batched inference", fine_tuning: "Fine-tuning",
  generation: "Autoregressive generation", scientific: "Scientific computing", mixed: "Mixed workload",
};
const sensors = {
  cpu: ["CPU utilization", "%"], user: ["User CPU", "%"], kernel: ["System CPU", "%"],
  ram: ["Memory use", "%"], network: ["Network traffic", "KiB/s"],
  gpu: ["GPU utilization", "%"], power: ["Power draw", "W"], clock: ["SM clock", "MHz"],
  temperature: ["Temperature", "°C"], memory_busy: ["Memory activity", "%"],
};
let study;
let level;
let pair;
let channel;
let focus = 0;
let domain = "time";
let timer;
let request = 0;

function escapeText(value) {
  const node = document.createElement("span");
  node.textContent = value;
  return node.innerHTML;
}

function number(value, digits = 2) {
  return Number(value.toFixed(digits)).toLocaleString("en-US", { maximumFractionDigits: digits });
}

function signed(value) {
  return (value > 0 ? "+" : "") + number(value);
}

function seconds(count) {
  return number(count * level.interval / 1000, 3) + " s";
}

function entry(run) {
  return level.data[run.id];
}

function activeButtons(container, index) {
  const buttons = byId(container).querySelectorAll("button");
  buttons.forEach((button, position) => button.setAttribute("aria-pressed", index === position));
}

function points(values, x, y) {
  return values.map((value, index) => `${x(index).toFixed(2)},${y(value).toFixed(2)}`).join(" ");
}

function runCards() {
  pair.forEach((run, index) => {
    const label = byId(index === 0 ? "runA" : "runB");
    const meta = `Run ${run.id} · ${run.family} · ${level.count} samples · ${seconds(level.count).replace(" ", "\u00a0")}`;
    label.querySelector(".runInfo").innerHTML = `<strong>${tasks[run.task]}</strong>${escapeText(meta)}`;
    const select = label.querySelector("select");
    select.replaceChildren();
    for (const option of study.runs) {
      const title = `Run ${option.id} · ${tasks[option.task]} · ${option.family} · Seed ${option.seed}`;
      select.add(new Option(title, option.id));
    }
    select.value = run.id;
    select.onchange = () => {
      const chosen = study.runs.find(item => item.id === select.value);
      if (chosen === pair[1 - index]) {
        pair.reverse();
      } else {
        pair[index] = chosen;
      }
      updateExplorer();
    };
    const values = entry(run).time[channel];
    const low = Math.min(...values);
    const range = Math.max(...values) - low || 1;
    const spark = label.querySelector(".spark");
    spark.setAttribute("viewBox", "0 0 128 38");
    spark.setAttribute("preserveAspectRatio", "none");
    const path = points(values, i => 128 * i / (values.length - 1), value => 34 - 30 * (value - low) / range);
    spark.innerHTML = `<polyline points="${path}" vector-effect="non-scaling-stroke"/>`;
  });
}

function axis(low, high, count) {
  const rough = (high - low) / count || 1;
  const power = 10 ** Math.floor(Math.log10(rough));
  const step = [1, 2, 2.5, 5, 10].find(size => size * power >= rough) * power;
  const min = Math.floor(low / step) * step;
  const max = Math.ceil(high / step) * step;
  return { min, max: Math.max(max, min + step), step };
}

function tooltip(event, text) {
  const tip = byId("tip");
  tip.innerHTML = text;
  tip.hidden = false;
  tip.style.left = Math.min(event.clientX + 15, innerWidth - tip.offsetWidth - 10) + "px";
  tip.style.top = Math.max(6, event.clientY - tip.offsetHeight - 10) + "px";
}

function chart(id, series, unit, frequency = false, comparison = null) {
  const container = byId(id);
  const width = container.clientWidth;
  const height = container.clientHeight;
  if (!width) return;
  const evidence = id === "evidence";
  const samples = series[0].values.length;
  const values = series.flatMap(item => item.values);
  if (evidence) values.push(-study.bound, study.bound);
  if (frequency) values.push(0);
  const scale = axis(Math.min(...values), Math.max(...values), evidence ? 4 : 5);
  const left = unit === "KiB/s" || Math.max(...values.map(Math.abs)) >= 1000 ? 76 : 52;
  const right = width - 15;
  const bottom = height - 30;
  const y = value => bottom - (value - scale.min) / (scale.max - scale.min) * (bottom - 15);
  const x = index => left + (right - left) * (index + 1) / samples;
  function xText(index) {
    if (comparison) return `${number((index + 1) / 10)} s`;
    if (frequency) return `${number(entry(pair[0]).hz[index], 3)} Hz`;
    return seconds(index + 1);
  }
  const label = (xx, yy, text, anchor) =>
    `<text x="${xx}" y="${yy}" text-anchor="${anchor}">${text}</text>`;
  const line = (yy, style) =>
    `<line x1="${left}" x2="${right}" y1="${yy}" y2="${yy}" class="${style}"/>`;
  const title = evidence ? "Log-likelihood ratio" : sensors[channel][0];
  let svg = `<svg role="img" aria-label="${comparison || title} by ${frequency ? "frequency" : "time"}">`;
  for (let tick = scale.min; tick < scale.max + scale.step / 2; tick += scale.step) {
    svg += line(y(tick), "grid");
    const suffix = unit === "%" || !unit ? unit : " " + unit;
    svg += label(left - 10, y(tick) + 4, number(tick, 4) + suffix, "end");
  }
  const divisions = Math.min(samples, Math.max(2, Math.min(8, Math.floor((right - left) / 86))));
  for (let i = 0; i <= divisions; i++) {
    const index = Math.round(samples * i / divisions) - 1;
    let text = frequency ? "0 Hz" : "0 s";
    if (index >= 0) text = xText(index);
    svg += label(x(index), height - 5, text, i === divisions ? "end" : "middle");
  }
  if (evidence) {
    svg += line(y(study.bound), "bound") + line(y(-study.bound), "bound");
  }
  for (const item of series) {
    const coordinates = points(item.values, x, y);
    const gradient = `${id}-${item.color.slice(1)}`;
    svg += `<defs><linearGradient id="${gradient}" x2="0" y2="1">
      <stop stop-color="${item.color}" stop-opacity=".14"/>
      <stop offset="1" stop-color="${item.color}" stop-opacity=".01"/>
      </linearGradient></defs>
      <polygon fill="url(#${gradient})" points="${x(0)},${bottom} ${coordinates} ${right},${bottom}"/>
      <polyline class="series" points="${coordinates}" stroke="${item.color}"/>`;
  }
  svg += '<g class="marker"></g><g class="hover"></g></svg>';
  container.innerHTML = svg;
  function mark(index, className) {
    const marker = container.querySelector(className);
    marker.innerHTML = `<line x1="${x(index)}" x2="${x(index)}" y1="12" y2="${bottom}" class="guide"/>`;
    for (const item of series) {
      marker.innerHTML += `<circle cx="${x(index)}" cy="${y(item.values[index])}" r="4.5"
        fill="${item.color}" stroke="white" stroke-width="2"/>`;
    }
  }
  function nearest(event) {
    const position = event.clientX - container.getBoundingClientRect().left - left;
    return Math.max(0, Math.min(samples - 1, Math.round(samples * position / (right - left)) - 1));
  }
  if (evidence) {
    container.mark = index => mark(index, ".marker");
    container.onclick = event => {
      stop();
      byId("cursor").value = nearest(event) + 1;
      showPrediction();
    };
  }
  container.onpointermove = event => {
    const index = nearest(event);
    mark(index, ".hover");
    const lines = series.map(item => `${item.name}: <b>${number(item.values[index], 3)} ${unit}</b>`);
    tooltip(event, [xText(index), ...lines].join("<br>"));
  };
  container.onpointerleave = () => {
    byId("tip").hidden = true;
    container.querySelector(".hover").replaceChildren();
  };
}

function plotSignals() {
  const [name, unit] = sensors[channel];
  byId("metricName").textContent = name;
  activeButtons("domain", domain === "time" ? 0 : 1);
  const series = pair.map((run, index) => ({
    values: entry(run)[domain][channel],
    color: colors[index],
    name: (index === 0 ? "A" : "B") + " · " + tasks[run.task],
  }));
  byId("legend").innerHTML = series.map(item =>
    `<span><i style="background:${item.color}"></i>${item.name}</span>`
  ).join("");
  chart("trace", series, unit, domain === "frequency");
}

function plotEvidence() {
  const values = entry(pair[focus]).evidence.map(point => point.llr);
  chart("evidence", [{ values, color: colors[focus], name: "Log ratio" }], "");
}

function reason(point) {
  if (point.n < study.minimum) return `Need ${study.minimum} observations before deciding.`;
  if (point.error > study.max_error) return "Both hypotheses fit poorly. This trace may be unfamiliar.";
  if (point.decision === study.unknown) return "Evidence is still between the decision bounds.";
  const direction = point.llr > 0 ? "above the upper" : "below the lower";
  return `Log ratio is ${direction} decision bound.`;
}

function compareLabel(run, point) {
  if (point.decision === study.unknown) return "";
  if (run.truth === "Control") return "Control assigned a binary label";
  if (run.truth === point.decision) return "Matches label";
  if (run.truth === "Training") return "Missed training";
  return "False alarm";
}

function showPrediction() {
  const run = pair[focus];
  const point = entry(run).evidence[byId("cursor").value - 1];
  const unknown = point.decision === study.unknown;
  byId("elapsed").textContent = `${seconds(point.n)} / ${seconds(level.count)}`;
  byId("evidence").mark?.(point.n - 1);
  byId("current").textContent = `Run ${focus ? "B" : "A"} · AR(1)`;
  const weight = 100 / (1 + Math.exp(-point.llr));
  let weightText = `${number(weight, 1)}%`;
  if (weight > 99.9) weightText = ">99.9%";
  if (weight < 0.1) weightText = "<0.1%";
  let weightPanel = `<div class="row weights">Training weight · equal priors <b>${escapeText(weightText)}</b></div>
    <div class="track"><div style="width:${weight}%"></div></div>`;
  if (point.error > study.max_error) weightPanel = "";
  const comparison = compareLabel(run, point);
  const badge = comparison ? `<span class="tag ${point.decision !== run.truth ? "warning" : ""}">${comparison}</span>` : "";
  byId("outcome").innerHTML = `
    <div class="row"><div class="verdict ${unknown ? "unsure" : ""}">${point.decision}</div>${badge}</div>
    <p>${reason(point)}</p>${weightPanel}`;
  const parts = point.parts.map((value, index) =>
    `<div class="row">${sensors[study.inputs[index]][0]}<code>${signed(value)}</code></div>`
  );
  byId("contributions").innerHTML = `<div class="row">Log-likelihood ratio <strong>${signed(point.llr)}</strong></div>${parts.join("")}`;
  const hardware = run.hardware;
  const first = entry(run).predictions["AR(1)"].first;
  const firstText = first ? `${first.decision} at ${seconds(first.n)}` : "None";
  const info = [
    `Bounds: ±${number(study.bound, 3)} · Error: ${number(point.error)} / ${study.max_error}`,
    `First decision over full run: ${firstText}`,
    `Known workload: ${tasks[run.task]} · ${run.truth}`,
    `Held out: ${run.family} · Seed ${run.seed} · Base batch ${run.batch}`,
    `Fitted on runs: ${run.fit_ids.join(", ")}`,
    `${hardware.gpu || hardware.cpu} · ${hardware.device.toUpperCase()} · PyTorch ${hardware.torch}`,
    `Captured ${run.started} · Native interval ${run.interval_ms} ms`,
    `Largest timing deviation: ${number(run.max_jitter_ms)} ms`,
    "Model weights are not calibrated probabilities.",
  ];
  byId("metadata").innerHTML = info.map(escapeText).join("<br>");
}

function stop() {
  clearInterval(timer);
  timer = null;
  byId("playback").setAttribute("aria-label", "Play evidence");
  byId("playback").innerHTML = '<svg><use href="#play"/></svg>';
}

function play() {
  if (timer) return stop();
  const cursor = byId("cursor");
  if (cursor.value === cursor.max) cursor.value = 1;
  showPrediction();
  byId("playback").setAttribute("aria-label", "Pause evidence");
  byId("playback").innerHTML = '<svg><use href="#pause"/></svg>';
  timer = setInterval(() => {
    cursor.stepUp();
    showPrediction();
    if (cursor.value === cursor.max) stop();
  }, level.interval);
}

function updateExplorer() {
  stop();
  activeButtons("intervals", study.levels.indexOf(level));
  activeButtons("focus", focus);
  document.documentElement.style.setProperty("--focus", colors[focus]);
  byId("cursor").max = level.count;
  byId("cursor").value = level.count;
  runCards();
  plotSignals();
  plotEvidence();
  showPrediction();
}

function table(headings, rows) {
  const columns = headings.map(text => `<th>${text}</th>`).join("");
  const body = rows.map(row => `<tr>${row.map(cell => `<td>${cell}</td>`).join("")}</tr>`).join("");
  return `<div class="table"><table><thead><tr>${columns}</tr></thead><tbody>${body}</tbody></table></div>`;
}

function benchmark() {
  const select = byId("horizon");
  const first = select.value === "first";
  byId("horizonName").textContent = select.selectedOptions[0].textContent;
  const methods = Object.keys(level.metrics);
  const binary = study.runs.filter(run => run.truth !== "Control").length;
  const controls = study.runs.length - binary;
  let html = `<p class="note">${binary} held-out neural runs and ${controls} controls. “Familiar” shows correct calls when fitting on other seeds of the same family. All other scores hold out the entire family. The paired subset includes only full training and batched inference on matched checkpoints.</p>
    <p class="note">Misses are training runs called inference. False alarms are inference runs called training. Abstentions count separately.</p>`;
  for (const method of methods) {
    const rows = study.levels.map(item => {
      const key = first ? "first" : Math.floor(item.count * Number(select.value));
      const stats = item.metrics[method][key];
      let duration = "—";
      if (first && stats.median_decision_ms) duration = number(stats.median_decision_ms / 1000, 3) + " s";
      if (!first) duration = number(key * item.interval / 1000, 3) + " s";
      const controlRate = controls ? `${stats.rejected} / ${controls}` : "—";
      const familiar = stats.familiar ? `${stats.familiar.correct} / ${binary}` : "—";
      return [
        `${item.interval} ms`, duration, familiar, `${stats.correct} / ${binary}`,
        `${stats.paired.correct} / ${stats.paired.training + stats.paired.inference}`,
        `${stats.training - stats.misses - stats.training_abstained} / ${stats.training}`,
        `${stats.misses} / ${stats.training}`, `${stats.false_alarms} / ${stats.inference}`,
        `${stats.abstained} / ${binary}`, controlRate,
      ];
    });
    const title = method === "AR(1)" ? "AR(1) · Sequential evidence" : method;
    html += `<article class="card"><h2>${title}</h2>${table([
      "Interval", first ? "Median time" : "Observation", "Familiar", "Held-out correct", "Paired correct", "Detected", "Misses",
      "False alarms", "Abstentions", "Controls rejected",
    ], rows)}</article>`;
  }
  const rows = study.runs.map((run, index) => {
    const inspect = `<button data-inspect="${index}">Run ${escapeText(run.id)} · ${tasks[run.task]}</button>`;
    const predictions = study.levels.map((item, position) => {
      const horizon = Math.floor(item.count * Number(select.value));
      const result = item.data[run.id];
      const point = first ? result.predictions["AR(1)"].first : result.evidence[horizon - 1];
      return `<button data-inspect="${index}" data-position="${position}">${point?.decision || study.unknown}</button>`;
    });
    return [inspect, escapeText(run.family), run.truth, ...predictions];
  });
  html += `<article class="card"><h2>Run decisions · AR(1)</h2>${table([
    "Inspect run", "Family", "Label", ...study.levels.map(item => `${item.interval} ms`),
  ], rows)}</article>`;
  html += `<p class="note">First decision uses the first eligible crossing, including wrong calls. Median time excludes controls and undecided runs. Fixed windows allow later reversals. Summary and spectral models use complete blocks of eight samples only.</p>`;
  byId("results").innerHTML = html;
}

function inspect(index, position) {
  const run = study.runs[index];
  const task = run.task === "batch" ? "training" : "batch";
  const match = study.runs.find(item => item.family === run.family && item.seed === run.seed && item.task === task);
  pair = [run, match || study.runs.find(item => item.task === task)];
  focus = 0;
  if (position !== undefined) level = study.levels[position];
  const horizon = byId("horizon").value;
  const selected = entry(run).predictions["AR(1)"].first;
  let count = Math.floor(Number(horizon) * level.count);
  if (horizon === "first") count = selected?.n || level.count;
  window.addEventListener("hashchange", () => {
    byId("cursor").value = count;
    showPrediction();
  }, { once: true });
  location.hash = "explorer";
}

function method() {
  const run = study.runs[0];
  const hardware = run.hardware;
  const device = hardware.gpu || hardware.cpu;
  byId("studyInfo").textContent = `${study.runs.length} recorded runs on ${device} at a native interval of ${run.interval_ms} ms. Each lasts ${seconds(level.count)}. Base batch: ${run.batch}. CPU threads: ${hardware.threads}. The only model inputs are aggregate telemetry readings.`;
  byId("inputInfo").textContent = `Classifier inputs: ${study.inputs.map(key => sensors[key][0]).join(", ")}. Each channel is standardized using only the fit runs. The other sensors are for inspection.`;
}

function navigate() {
  if (!study) return;
  stop();
  const pages = ["explorer", "benchmark", "research", "method"];
  let page = location.hash.slice(1);
  if (!pages.includes(page)) page = "explorer";
  for (const name of pages) {
    byId(name).hidden = page !== name;
    document.querySelector(`nav a[href="#${name}"]`).classList.toggle("active", page === name);
  }
  byId("studyActions").hidden = page !== "research";
  byId("pilotActions").hidden = page === "research";
  if (page === "research") loadResearch().catch(failure);
  if (page === "explorer") updateExplorer();
  if (page === "benchmark") benchmark();
  if (page === "method") method();
  window.scrollTo(0, 0);
}

async function fetchJson(path) {
  if (typeof archive !== "undefined") {
    const file = await offlineBlob(path);
    return JSON.parse(await file.text());
  }
  const response = await fetch(path);
  if (!response.ok) throw new Error(`Could not load ${path}`);
  return response.json();
}

async function offlineBlob(path) {
  const bytes = Uint8Array.from(atob(archive[path]), char => char.charCodeAt(0));
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  return new Response(stream).blob();
}

async function loadStudy() {
  const id = ++request;
  const select = byId("study");
  const index = select.value;
  const loaded = await fetchJson(`/${index}.json`);
  if (id !== request) return;
  study = loaded;
  level = study.levels[0];
  const primary = study.runs.find(run => run.task === "training" && run.family === "GRU")
    || study.runs.find(run => run.task === "training");
  const comparison = study.runs.find(run =>
    run.task === "batch" && run.seed === primary.seed && run.family === primary.family
  );
  pair = [primary, comparison];
  focus = 0;
  channel = study.channels[0];
  byId("deviceName").textContent = select.selectedOptions[0].dataset.device;
  byId("sensor").replaceChildren();
  for (const key of study.channels) {
    byId("sensor").add(new Option(sensors[key][0], key));
  }
  byId("sensor").value = channel;
  byId("intervals").innerHTML = study.levels.map((item, i) =>
    `<button data-level="${i}">${item.interval} ms</button>`
  ).join("");
  byId("rawFile").href = `/${index}.jsonl`;
  byId("rawFile").download = study.study;
  byId("reportFile").href = `/${index}.json`;
  byId("reportFile").download = study.study.replace(/\.jsonl$/, "") + "-report.json";
  byId("status").hidden = true;
  navigate();
}

function expand() {
  const expanded = byId("signals").classList.toggle("expanded");
  const button = byId("maximize");
  button.title = expanded ? "Close expanded chart" : "Expand chart";
  button.setAttribute("aria-label", button.title);
  button.innerHTML = `<svg><use href="#${expanded ? "close" : "expand"}"/></svg>`;
}

function failure(error) {
  byId("status").hidden = false;
  byId("status").textContent = `Unable to display the study: ${error.message}`;
  console.error(error);
}

async function start() {
  if (typeof archive !== "undefined") {
    document.addEventListener("click", async event => {
      const link = event.target.closest("a[download]");
      if (!link) return;
      const path = link.getAttribute("href");
      if (!archive[path]) return;
      event.preventDefault();
      const blob = await offlineBlob(path);
      const download = document.createElement("a");
      download.download = link.download;
      download.href = URL.createObjectURL(blob);
      download.click();
      setTimeout(() => URL.revokeObjectURL(download.href), 1000);
    });
  }
  const studies = await fetchJson("/studies.json");
  studies.forEach((item, index) => {
    const option = new Option(`${item.device} · ${item.name}`, index);
    option.dataset.device = item.device;
    byId("study").add(option);
  });
  byId("study").onchange = () => loadStudy().catch(failure);
  byId("sensor").onchange = event => {
    channel = event.target.value;
    runCards();
    plotSignals();
  };
  byId("swapRuns").onclick = () => {
    pair.reverse();
    updateExplorer();
  };
  byId("intervals").onclick = event => {
    const button = event.target.closest("button");
    if (!button) return;
    level = study.levels[button.dataset.level];
    updateExplorer();
  };
  byId("domain").onclick = event => {
    const button = event.target.closest("button");
    if (!button) return;
    domain = button.dataset.domain;
    plotSignals();
  };
  byId("focus").onclick = event => {
    const button = event.target.closest("button");
    if (!button) return;
    focus = Number(button.dataset.focus);
    updateExplorer();
  };
  byId("cursor").oninput = () => {
    stop();
    showPrediction();
  };
  byId("playback").onclick = play;
  byId("maximize").onclick = expand;
  byId("horizon").onchange = benchmark;
  byId("results").onclick = event => {
    const { inspect: index, position } = event.target.dataset;
    if (index !== undefined) inspect(index, position);
  };
  document.addEventListener("keydown", event => {
    if (event.key !== "Escape") return;
    byId("export").open = false;
    if (byId("signals").classList.contains("expanded")) expand();
  });
  document.addEventListener("click", event => {
    if (!event.target.closest("#export summary")) byId("export").open = false;
  });
  window.addEventListener("hashchange", navigate);
  const observer = new ResizeObserver(() => {
    if (!study || byId("explorer").hidden) return;
    plotSignals();
    plotEvidence();
    showPrediction();
  });
  observer.observe(byId("trace"));
  observer.observe(byId("evidence"));
  await loadStudy();
}

start().catch(failure);
