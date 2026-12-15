// The study is a reader for frozen, reproducible results, not a browser-side refit.
let studies;
let chapter = "meter";
const chapters = {
  meter: ["Meter design", "meter"],
  inspect: ["Inspection replay", "replay"],
  pool: ["Shared meter", "mixture"],
  reference: ["Reference test", "reference"],
  transfer: ["GPU transfer", "transfer"],
  fleet: ["Four GPUs", "fleet"],
};

function percent(value) {
  return (value * 100).toFixed(1) + "%";
}

function options(id, items, current) {
  const choices = Object.entries(items).map(([value, title]) =>
    `<option value="${escapeText(value)}" ${value === current ? "selected" : ""}>${escapeText(title)}</option>`
  );
  return `<select class="choice" id="${id}" aria-label="${id.replaceAll("-", " ")}">${choices.join("")}</select>`;
}

function panel(title, contents, tools = "") {
  return `<article class="card"><div class="row"><h2>${title}</h2>${tools}</div>${contents}</article>`;
}

function squares(energy) {
  const rows = ["Fast", " ", " ", " ", "Slow"];
  const totals = energy.map(packet => packet.reduce((sum, value) => sum + value, 0));
  return rows.map((name, band) => {
    const cells = energy.map((packet, index) => {
      const share = packet[band] / Math.max(totals[index], 1e-12);
      const strength = Math.log1p(share * 150) / Math.log(151);
      const title = `${(index / 5).toFixed(1)}–${((index + 1) / 5).toFixed(1)} s · Scale ${band + 1}: ${percent(share)}`;
      return `<i style="--heat:${strength}" title="${title}"></i>`;
    });
    return `<span>${name}</span>` + cells.join("");
  }).join("");
}

function barRows(items) {
  return items.map(([label, value, color]) =>
    `<div class="barRow"><span>${label}</span><div><i style="width:${percent(value)};background:${color}"></i></div>
     <strong>${percent(value)}</strong></div>`
  ).join("");
}

function meterPage() {
  const budget = options("payload", { "100": "100 bytes / s", "20": "20 bytes / s" }, "100");
  const time = options("duration", { 1: "1 second", 2: "2 seconds", 3: "3 seconds", 4: "4 seconds", 5: "5 seconds" }, "5");
  byId("chapter").innerHTML = panel("Same bandwidth, different measurements",
    `<p>Balanced accuracy on 510 training and 170 inference recordings. Each comparison sends the same number of 32-bit values. The meter samples internally at 9.766 MHz.</p>
     <div id="payloadBars"></div><div id="payloadDetails"></div>`, `<div class="actions">${budget}${time}</div>`) +
    panel("Where does the detector fail?",
      `<p>Every tile holds out one model lineage. A darker tile means higher balanced accuracy. Select a tile to inspect that lineage’s recordings.</p>
       <div class="lineageGrid" id="lineages"></div><p id="dispersion"></p>`) +
    panel("Stress tests outside the binary task", `<div id="openSet"></div>
      <p>All non-AI workloads and stress traces were excluded from fitting. A binary vote forces a choice even for a scientific workload. No vote threshold here certifies a violation.</p>`) +
    panel("Reference: published features", `<p>Independent binary reanalysis of the authors’ full-window feature tables. The same 1,610 recordings recur at nine digitizer rates. Feature-table rows are never counted as additional captures.</p>
      ${table(["Digitizer rate", "Balanced accuracy", "Training detected", "False alarms", "Worst lineage"],
        studies.published.map(item => [`${number(item.hz / 1000, 1)} kHz`, percent(item.balanced),
          `${item.detected} / 510`, `${item.false} / 170`, percent(item.worst)]))}
      <p>This differs from the original paper’s three-way task and validation scheme.</p>`);
  byId("payload").onchange = updateMeter;
  byId("duration").onchange = updateMeter;
  updateMeter();
}

function updateMeter() {
  const hz = Number(byId("payload").value) / 4;
  const second = Number(byId("duration").value) - 1;
  const keys = [`mean-${hz}`, `rms-${hz}`, `scales-${hz / 5}`];
  const labels = [`Signed mean · ${hz} Hz`, `RMS · ${hz} Hz`, `Five scales · ${hz / 5} Hz`];
  const palette = ["#969fb7", colors[1], colors[0]];
  const rows = keys.map(key => studies.meter.meters[key][second]);
  if (hz === 25) {
    rows.push(studies.codec.prefixes[second]);
    labels.push("5-bit codec · 25 Hz");
    palette.push("#345493");
  }
  byId("payloadBars").innerHTML = barRows(rows.map((item, i) => [labels[i], item.balanced, palette[i]]));
  let codecNote = "";
  if (hz === 25) {
    codecNote = "<p>The exploratory codec packs 125 measurements into 100 bytes. Each one-second block has 20 bytes of log-scale bounds, 79 packed bytes and a version byte. It preserves timing at the cost of precision and up to one second of buffering.</p>";
  }
  byId("payloadDetails").innerHTML = table(
    ["Payload", "Training detected", "False alarms", "Worst lineage"],
    rows.map((item, i) => [labels[i], `${item.detected} / 510`, `${item.false} / 170`, percent(item.worst)])
  ) + codecNote;
  const scales = rows[2];
  const rms = rows[1];
  byId("lineages").innerHTML = Object.entries(scales.lineages).map(([name, result]) => {
    const title = `${result.detected}/${result.training} detected · ${result.false}/${result.inference} false alarms`;
    const shade = Math.max(0, (result.balanced - 0.5) * 2);
    return `<button class="${shade < 0.5 ? "low" : ""}" data-lineage="${name}" title="${title}" style="--shade:${shade}">
      ${name}<b>${percent(result.balanced)}</b><small>RMS ${percent(rms.lineages[name].balanced)}</small></button>`;
  }).join("");
  const contrast = studies.meter.contrast;
  byId("dispersion").textContent = `Tiles show ${labels[2]} versus ${labels[1]}. In the planned 100-byte/s, five-second comparison, the scale meter improved on ${contrast.improved} of 14 lineages. The paired bootstrap range spans zero.`;
  byId("lineages").onclick = event => {
    const tile = event.target.closest("button");
    if (tile) {
      researchPage("inspect", tile.dataset.lineage);
      byId("chapters").scrollIntoView({ block: "start" });
    }
  };
  byId("openSet").innerHTML = table(
    ["Payload", "Non-AI called training", "Stress runs detected", "Diluted LoRA detected"],
    rows.map((item, i) => [labels[i], `${item.controls_called_training} / 250`,
      `${item.stress_detected} / 680`, item.by_variant.lora_dilute.join(" / ")])
  );
}

function inspectionPage(lineage) {
  const groups = [...new Set(studies.replay.map(item => item.group))].sort();
  const selection = options("lineage", Object.fromEntries(groups.map(name => [name, name])), lineage);
  const stopping = studies.meter.stopping;
  const rules = [["First 90% vote", stopping.naive], ["Rank · 10%", stopping.rank10], ["Rank · 5%", stopping.rank05]];
  const frequency = options("training-prevalence", { 2: "1 in 2", 10: "1 in 10", 100: "1 in 100",
    1000: "1 in 1,000", 10000: "1 in 10,000" }, "1000");
  byId("chapter").innerHTML = panel("Replay a measured H200 recording",
    `<div id="inspectSource"></div><div id="capturePlot"></div>`, selection) +
    panel("How often would a flag be right?",
      `<p>Assume the selected share of jobs is training. Apply the observed five-second rates to 10,000 hypothetical jobs, all either training or inference.</p>
       <div id="baseRates"></div>
       <p>Illustration only. The rates may change on new hardware or workloads. No non-AI or stress cases enter this calculation.</p>`, frequency) +
    panel("The cost of abstaining", `<p>Exploratory sweep of the five-second, 5 Hz scale meter. The model abstains between the two vote cutoffs. Choosing a threshold after inspecting these results does not guarantee a future error rate.</p>
      ${table(["Vote cutoff", "Training detected", "False alarms", "Misses", "No decision", "Non-AI rejected"],
        Object.entries(studies.sensitivity.selective).map(([threshold, row]) =>
          [percent(Number(threshold)), `${row.detected} / 510`, `${row.false} / 170`, row.missed,
            `${row.abstained} / 680`, `${row.non_ai_abstained} / 250`]))}`) +
    panel("Can the inspector stop early?",
      `<p>Separate experiment: four fitting lineages, nine calibration lineages and one held-out lineage at a time. The rank test compares the strongest contrary vote so far against each calibration lineage’s worst vote over all five seconds.</p>
       ${table(["Stopping rule", "Training detected", "False alarms", "Misses", "No decision"],
         rules.map(([name, row]) => [name, `${row.detected} / ${row.training}`, `${row.false} / ${row.inference}`,
           row.missed, `${row.abstained} / ${row.training + row.inference}`]))}
       <p>Nine calibration groups give ranks in increments of 1/10. A 5% cutoff cannot exclude a class here. Rank validity assumes exchangeable lineages; this curated collection cannot establish that assumption.</p>
       <p><a href="/stopping.json" download="stopping.json">Download all rank paths ↓</a></p>`);
  byId("lineage").onchange = listTraces;
  byId("training-prevalence").onchange = updateBaseRates;
  updateBaseRates();
  listTraces();
}

function updateBaseRates() {
  const training = 10000 / Number(byId("training-prevalence").value);
  const tests = [
    ["5 Hz scale meter", studies.meter.meters["scales-5"][4]],
    ["25 Hz 5-bit codec", studies.codec.prefixes[4]],
    ["Eight-source simulation", studies.mixture.direct[8]],
  ];
  const rows = tests.map(([name, sample]) => {
    const hits = training * sample.detected / sample.training;
    const errors = (10000 - training) * sample.false / sample.inference;
    return [name, number(hits, 1), number(errors, 1), percent(hits / (hits + errors))];
  });
  byId("baseRates").innerHTML = table(["Detector", "True flags", "False flags", "Share true"], rows);
}

function listTraces() {
  const group = byId("lineage").value;
  const records = studies.replay.filter(trace => trace.group === group);
  const choices = Object.fromEntries(records.map(item => [item.id, item.id]));
  const initial = records.find(item => item.task === "inference") || records[0];
  byId("inspectSource").innerHTML = options("recording", choices, initial.id);
  byId("recording").onchange = showTrace;
  showTrace();
}

function showTrace() {
  const record = studies.replay.find(item => item.id === byId("recording").value);
  const trial = studies.stopping[record.id];
  const headings = ["Elapsed", "Training vote", "Binary call"];
  if (trial) headings.push("Separate fit vote", "Inference p", "Training p", "10% rule");
  let stopped = false;
  const rows = record.scores.map((score, index) => {
    const row = [`${index + 1} s`, percent(score), score >= 0.5 ? "Training" : "Inference"];
    if (trial) {
      const ranks = trial.ranks[index];
      const candidates = ["Inference", "Training"].filter((_, i) => ranks[i] > 0.1);
      let status = "Observing";
      if (stopped) {
        status = "Stopped";
      } else if (candidates.length === 1) {
        status = candidates[0];
        stopped = true;
      } else if (!candidates.length || index === 4) {
        status = "Insufficient evidence";
      }
      row.push(percent(trial.vote[index]), ...ranks.map(rank => rank.toFixed(1)), status);
    }
    return row;
  });
  let note = "The first vote column uses the leave-lineage-out classifier. Each second uses only its observed prefix.";
  if (record.task === "other") note = "Non-AI recordings are scored by a binary classifier fit on all genuine neural recordings.";
  if (trial) note += " The separate fit and rank columns use the four-lineage stopping experiment below. The first singleton ends that test.";
  byId("capturePlot").innerHTML = `<div class="energyCard"><div class="row">Scale energy share · 5 Hz<span>Label: ${record.task}</span></div>
    <div class="energyGrid">${squares(record.energy)}</div>
    <div class="row timeLabels"><span>0 s</span><span>1 s</span><span>2 s</span><span>3 s</span><span>4 s</span><span>5 s</span></div></div>
    <p>Brighter cells contain a larger share of packet energy (log color scale). Each column represents 200 ms; hover for exact shares.</p>
    ${table(headings, rows)}<p>${note} Scores are votes, not calibrated probabilities.</p>`;
}

function poolPage() {
  const mixtures = studies.mixture;
  const size = options("sources", { 1: "1 source", 2: "2 sources", 4: "4 sources", 8: "8 sources" }, "8");
  byId("chapter").innerHTML = panel("One training job among inference jobs",
    `<p><b>Digital simulation.</b> Each panel replaces one of N inference recordings with full fine-tuning or LoRA. We average the signed signals before measurement. All sources are separately captured traces of the same H200, not simultaneous devices.</p>
      <div id="poolBars"></div><div id="poolInfo"></div>`, size) +
    panel("How fast does the signal degrade?",
      `<p>“Before” measures the average waveform. “After” combines energies from individual meters and drops cross terms. We refit for every panel size. The shortcut cannot recover phase information.</p>
       ${panelChart(mixtures)}
       ${table(["Sources", "Before · balanced", "After · balanced", "Full detected", "LoRA detected", "False alarms"],
         Object.entries(mixtures.direct).map(([n, item]) => [n, percent(item.balanced), percent(mixtures.shortcut[n].balanced),
           `${item.full} / 170`, `${item.lora} / 170`, `${item.false} / 170`]))}
       <p>Focal and background traces always stay inside one lineage fold. Panels reuse donors, so the 510 outcomes per size are dependent. No cooling, network, conversion losses or interactions between GPUs are modeled.</p>`) +
    panel("A small average error can hide a large fluctuation",
      `<p>At eight sources, the shortcut discards cross terms between current traces. Their signed average is near zero, but the size of the error depends on the time scale. Each difference is normalized by the panel’s mean shortcut energy for that scale.</p>
       ${table(["Scale", "Signed average", "Median RMS error", "Second corpus · RMS"],
         studies.audit[8].original.mean_signed.map((value, i) =>
           [["1 · Fastest", "2", "3", "4", "5 · Slowest"][i], percent(value),
             percent(studies.audit[8].original.median_rms[i]), percent(studies.audit[8].replication.median_rms[i])]))}
       <p>On a second H200 corpus, shortcut accuracy at eight sources was 42.5% versus 53.0% for the combined waveform. The direction of the bias did not generalize.</p>`) +
    panel("Predicting eight-source error from two sources",
      `<p>For independent, centered sources with matching covariance, relative RMS error scales as √(2 − 2/N) times its two-source value. We estimated it on one bank of inference recordings and predicted the other, then swapped banks.</p>
       <div id="forecast"></div>
       <p>This predicts the size of the missing cross terms, not the detector’s accuracy. The table uses whole-bank normalization and only inference panels, unlike the all-workload summary above. See page 5 of the report for the derivation.</p>`,
      options("forecast-size", { 4: "Four sources", 8: "Eight sources" }, "8"));
  function forecast() {
    const data = studies.interference.replication;
    const row = data[byId("forecast-size").value];
    byId("forecast").innerHTML = table(["Scale", "Median effective dimension", "Forecast RMS", "Observed RMS"],
      row.observed.map((value, i) => [i + 1, number(data.median_rank[i], 1), percent(row.predicted[i]), percent(value)])) +
      `<p>Median prediction error factor (1 is exact): <b>${number(row.rank.median_factor, 3)}×</b> for the formula,
       ${number(row.flat.median_factor, 3)}× for carrying forward the two-source value and ${number(row.white.median_factor, 3)}× under white noise.</p>`;
  }
  byId("forecast-size").onchange = forecast;
  forecast();
  function update() {
    const count = byId("sources").value;
    const direct = mixtures.direct[count];
    byId("poolBars").innerHTML = barRows([
      ["Before metering", direct.balanced, colors[0]],
      ["After metering", mixtures.shortcut[count].balanced, colors[1]],
      ["Paired ordering", direct.paired, "#949eb4"],
      ["Other panel", direct.other_panel, "#949eb4"],
    ]);
    byId("poolInfo").innerHTML = `<p>Balanced accuracy for the first two bars. Paired ordering counts how often the training panel gets a higher vote than its inference counterpart (ties count half). “Other panel” instead uses a different inference panel for the same model. These rankings require references, and panels may share donors.</p>`;
  }
  byId("sources").onchange = update;
  update();
}

function panelChart(mixtures) {
  const position = i => 60 + i * 210;
  const height = value => 230 - 4 * (value * 100 - 50);
  const axis = [50, 60, 70, 80, 90, 100].map(value => {
    const y = height(value / 100);
    return `<line class="grid" x1="60" x2="690" y1="${y}" y2="${y}"/>
      <text x="49" y="${y + 4}" text-anchor="end">${value}%</text>`;
  });
  const ticks = [1, 2, 4, 8].map((count, index) =>
    `<text x="${position(index)}" y="255" text-anchor="middle">${count} GPU${count === 1 ? "" : "s"}</text>`);
  const paths = ["direct", "shortcut"].map((method, i) => {
    const values = Object.values(mixtures[method]).map(item => item.balanced);
    const dots = values.map((value, index) =>
      `<circle cx="${position(index)}" cy="${height(value)}" r="5" fill="${colors[i]}"><title>${percent(value)}</title></circle>`);
    return `<polyline stroke="${colors[i]}" stroke-width="3" points="${points(values, position, height)}"/>
      ${dots.join("")}<text x="704" y="${height(values[3]) + 5}" style="fill:${colors[i]}">${percent(values[3])}</text>`;
  });
  return `<div class="legend"><span><i style="background:${colors[0]}"></i>Before metering</span>
    <span><i style="background:${colors[1]}"></i>After metering</span></div>
    <div class="chart comparison"><svg role="img" aria-label="Balanced accuracy by source count" viewBox="0 0 770 263">
    ${axis.join("")}${ticks.join("")}${paths.join("")}</svg></div>`;
}

function referencePage() {
  const packet = options("reference-meter", { coarse: "5 Hz · float32", packed: "25 Hz · 5-bit" }, "coarse");
  const gain = options("measurement-gain", { "0.9": "−10%", "0.95": "−5%", "0.98": "−2%", "0.99": "−1%",
    "1": "No drift", "1.01": "+1%", "1.02": "+2%", "1.05": "+5%", "1.1": "+10%" }, "1");
  const sensors = studies.reference.gpu;
  byId("chapter").innerHTML = panel("What if the inspector knows the baseline?",
    `<p>Second campaign: 300 measured H200 traces from Kimpson’s replication set. For each of five model sizes, we compare simulated eight-source panels with and without a bank of ten known inference panels. No source recording is shared between the measured panel and its reference.</p>
     <div id="enrollment"></div>
     <div class="row"><h2>Change the probe gain</h2>${gain}</div>
     <p>Stress test: change only the measured waveform’s amplitude. Keep the reference and the fitted model fixed.</p>
     <div id="drift"></div>`, packet) +
    panel("Do the references have to match?", `<div id="mismatch"></div>`) +
    panel("A check on the original H200 corpus",
      `<p>Use a single same-model, same-size inference panel with no shared donor recordings. At four sources, only 99 of 170 focal positions have a disjoint reference. Both methods are evaluated on exactly that subset.</p>
       ${table(["Panel size", "Eligible positions", "Blind", "Matched reference", "False alarms"],
         [1, 2, 4, 8].map(n => {
           const item = studies.audit[n].matched;
           if (!item) return [n, "0 / 170", "—", "Unavailable", "—"];
           return [n, `${item.blind.inference} / 170`, percent(item.blind.balanced), percent(item.matched.balanced),
             `${item.blind.false} → ${item.matched.false}`];
         }))}
       <p>Eight-source reference and test panels would require 16 separate donor traces per model. The first corpus has ten. An overlapping reference would compromise this test.</p>`) +
    panel("Does the result hold on GPU counters?",
      `<p>Matched training and inference on physical L4, A100 and H100 GPUs. References use the other two seeds of the same model and GPU type. “Wrong batch” uses the other batch size for both fitting and testing.</p>
       ${table(["Held out", "No reference", "Matched", "Wrong batch"],
         ["device", "family", "both"].map((key, i) => [
           ["GPU", "Family", "Both"][i], ...["blind", "enrolled", "wrong_batch"].map(mode => percent(sensors[`${key}-${mode}`].balanced)),
         ]))}<p>Balanced accuracy on 144 complete matched runs. The other tasks are excluded here.</p>`);
  byId("reference-meter").onchange = updateReference;
  byId("measurement-gain").onchange = updateReference;
  updateReference();
}

function updateReference() {
  const kind = byId("reference-meter").value;
  const data = studies.transport.panels;
  const tests = studies.reference[kind];
  const gain = byId("measurement-gain").value;
  const row = gain === "1" ? tests.matched : tests[`gain-${gain}`];
  const clean = data[`direct-${kind}-reference`][8];
  const blind = data[`direct-${kind}-blind`][8];
  byId("enrollment").innerHTML = barRows([
    ["No reference", blind.balanced, "#929ab2"],
    ["Matched reference", clean.balanced, colors[0]],
    ["Log-ratio features", studies.invariant[kind][8].referenced.balanced, colors[1]],
  ]) + `<p>Balanced accuracy. Log ratios remove a shared gain factor before quantization, at a cost in clean performance. These 200 panel outcomes reuse sources; there are only five model sizes.</p><hr>`;
  byId("drift").innerHTML = barRows([["With reference", row.balanced, colors[0]]]) +
    `<p>${row.detected} of 100 training panels detected · ${row.false} of 100 all-inference panels falsely flagged.</p>`;
  const mean = key => tests.mismatch.reduce((total, pair) => total + pair[key].balanced, 0) / tests.mismatch.length;
  byId("mismatch").innerHTML = barRows([
    ["Right model", mean("clean"), colors[1]], ["Wrong model", mean("wrong"), "#c27654"],
  ]) + `<p>For each ordered pair, the forest trains on the other three subjects. These averages span 20 dependent comparisons. A known reference helps only under conditions resembling its collection.</p>
    <p>Fitting directly on the first corpus and transferring a relative-dynamics detector without local fitting reached ${percent(studies.transport.cross[`${kind}-relative`].balanced)} on the second corpus’s single-source task. The measurement chain and workloads changed together.</p>`;
}

function transferPage() {
  const machine = studies.machine;
  const kind = options("features", { absolute: "Absolute + dynamics", relative: "Relative dynamics" }, "absolute");
  const interval = options("cadence", { 100: "100 ms", 200: "200 ms", 400: "400 ms", 800: "800 ms" }, "100");
  const trim = options("warmup", { 0: "Full 8 seconds", 20: "Trim first 2 s" }, "0");
  byId("chapter").innerHTML = panel("Can the classifier recognize a new GPU?",
    `<p>378 runs on L4, A100 and H100 GPUs. The matched test uses 72 full-training and 72 batched-inference runs. Each split refits the classifier on the remaining conditions.</p>
     <div class="actions settings">${kind}${interval}${trim}</div>
     <div id="transferBars"></div><div id="transferTable"></div>`) +
    panel("Beyond matched training and inference", `<p>How often did the model call each unfamiliar workload training?</p><div id="extras"></div>
     <p>These runs never entered fitting. The mixed workloads enqueue updates and inference on separate CUDA streams. Actual overlap was not measured.</p>`) +
    panel("What if we erase every measurement value?",
      `<p>Keep just the fraction of adjacent samples that are exactly equal on each channel. Below, each classifier sees only four repeat rates. Neither the test seed nor its neural family enters fitting.</p>
       ${barRows([["GPU type · 3 classes", machine.all.device.correct / machine.all.device.total, colors[0]],
                   ["Task · 2 classes", machine.all.task.correct / machine.all.task.total, colors[1]]])}
       <p>Chance levels are 33.3% and 50%, respectively. The table shows repeat fractions across 144 matched runs. Repetitions can reflect sensor averaging, rounding or genuinely steady workloads.</p>
       ${table(["GPU", "Power", "GPU activity", "Memory activity", "Clock"],
          machine.device_order.map(name => [name, ...machine.equal[name].map(percent)]))}`);
  for (const id of ["features", "cadence", "warmup"]) byId(id).onchange = updateTransfer;
  updateTransfer();
}

function updateTransfer() {
  const key = ["features", "warmup", "cadence"].map(id => byId(id).value).join("-");
  const scores = studies.transfer[key];
  const titles = { seed: "New seed", device: "New GPU", family: "New family", both: "Both new" };
  const rows = Object.entries(scores);
  byId("transferBars").innerHTML = barRows(rows.map(([name, item]) =>
    [titles[name], item.balanced, name === "seed" ? colors[1] : colors[0]]));
  byId("transferTable").innerHTML = table(
    ["Held out", "L4", "A100", "H100", "Training detected", "False alarms"],
    rows.map(([name, item]) => [titles[name], ...["L4", "A100-40GB", "H100"].map(gpu => percent(item.devices[gpu].balanced)),
      `${item.detected} / 72`, `${item.false} / 72`])
  ) + "<p>Balanced accuracy by test device. “Both new” excludes every example sharing either the test family or its GPU type. Only complete averaging blocks are kept.</p>";
  byId("extras").innerHTML = table(
    ["Held out", "Fine-tuning", "Generation", "Mixed", "Scientific"],
    rows.map(([name, item]) => [titles[name], ...["fine_tuning", "generation", "concurrent", "scientific"]
      .map(task => item.by_task[task].join(" / "))])
  );
}

function fleetPage() {
  const record = studies.fleet;
  const menus = [
    options("allocation", record.quality.gpu, "L4"),
    options("architecture", { Transformer: "Transformer", GRU: "GRU", Conv: "Conv", Mixer: "Mixer" }, "Transformer"),
    options("batch", { 16: "Batch 16", 128: "Batch 128" }, "128"),
    options("repeat", { 201: "Seed 201", 202: "Seed 202", 203: "Seed 203" }, "201"),
  ];
  const fields = options("field", { watts: "Total power", busy: "Mean GPU activity", spread: "Activity spread",
    clock: "Mean clock", memory: "Mean memory activity" }, "spread");
  const holdout = options("test-fold", { device: "New allocation", family: "New family", both: "Both new" }, "device");
  const negatives = options("fit-negatives", { standard: "Uniform inference", diverse: "Both inference types" }, "standard");
  byId("chapter").innerHTML = panel("Four boards running at once",
    `<p>Concurrent measurements, not waveform simulations. Each GPU runs its own job. Three keep serving the same inference workload, while the fourth either matches them, trains, or serves inference at a different batch size.</p>
     <div class="actions settings">${menus.join("")}</div>
     <div class="legend"><span><i style="background:${colors[1]}"></i>Uniform inference</span>
       <span><i style="background:${colors[0]}"></i>One training</span>
       <span><i style="background:#bf6b33"></i>Different batch</span></div>
     <div id="fleetTrace" class="chart"></div><p id="fleetCaption"></p>`, fields) +
    panel("Is the detector finding training or just a different job?",
      `<p>Each four-field payload includes total power, mean GPU activity and mean memory activity. Compare keeping mean clock with substituting the cross-board standard deviation of GPU activity. A mixed batch is still inference.</p>
       <div class="actions settings">${holdout}${negatives}</div><div id="fleetResults"></div>
       <p>All columns count training calls out of 48 runs per condition. “Reference” subtracts the median of two normal inference runs from different seeds on that allocation. Including both inference types changes the fit, not the test population.</p>
       <p>Each device type is represented by one allocation. Workloads are independent; four training jobs are not one distributed training run.</p>`) +
    panel("Within each matched block",
      `<p>In 48 groups matched on hardware, model family, batch and seed, compare the median activity spread during the five-second runs. No fitted classifier is involved.</p>
       ${table(["Compared with uniform inference", "Higher", "Tied", "Lower", "Median change"],
         ["one", "different_batch", "all"].map((name, index) => {
           const item = record.paired.spread[name + "-inference"];
           return [["One training", "Different batch", "All training"][index],
             item.above, item.tied, item.below, signed(item.median) + " pp"];
         }))}`);
  for (const name of ["allocation", "architecture", "batch", "repeat", "field"]) byId(name).onchange = fleetTrace;
  for (const name of ["test-fold", "fit-negatives"]) byId(name).onchange = fleetScores;
  fleetTrace();
  fleetScores();
  const plot = byId("fleetTrace");
  const observer = new ResizeObserver(() => {
    if (plot.isConnected && !byId("research").hidden) fleetTrace();
    else observer.disconnect();
  });
  observer.observe(plot);
}

function fleetTrace() {
  const chosen = studies.fleet.runs.filter(run =>
    run.sku === byId("allocation").value && run.family === byId("architecture").value &&
    run.batch === Number(byId("batch").value) && run.seed === Number(byId("repeat").value)
  );
  const key = byId("field").value;
  const styles = [
    ["inference", "Uniform inference", colors[1]],
    ["one", "One training", colors[0]],
    ["different_batch", "Different batch", "#bf6b33"],
  ];
  const series = styles.map(([mode, name, color]) => ({
    color, name, values: chosen.find(run => run.mode === mode)[key],
  }));
  const units = { watts: "W", spread: "pp", memory: "%", busy: "%", clock: "MHz" };
  chart("fleetTrace", series, units[key], false, byId("field").selectedOptions[0].textContent);
  const quality = studies.fleet.quality;
  byId("fleetCaption").textContent = `Five seconds at 100 ms intervals. Activity spread is in percentage points (pp). Across ${quality.samples.toLocaleString()} readings, the 99th percentile time to query all four cards was ${number(quality.query_ms[1], 3)} ms. Sensor refresh may be slower.`;
}

function fleetScores() {
  const split = byId("test-fold").value;
  const training = byId("fit-negatives").value;
  const rows = [];
  for (const fourth of ["clock", "spread"]) {
    for (const reference of ["blind", "enrolled"]) {
      const flags = studies.fleet.results[`${fourth}-${reference}-${training}`][split].flagged;
      const label = fourth === "clock" ? "Clock" : "Spread";
      const suffix = reference === "enrolled" ? " + reference" : "";
      rows.push([label + suffix, flags.one, flags.inference, flags.different_batch, flags.all]);
    }
  }
  byId("fleetResults").innerHTML = table(
    ["Fourth field", "One training", "Uniform inference", "Different batch", "All training"], rows
  );
}

function researchPage(name, lineage = "ossmoe20b") {
  chapter = name;
  const file = chapters[name][1] + ".json";
  byId("researchExport").href = "/" + file;
  byId("researchExport").download = file;
  activeButtons("chapters", Object.keys(chapters).indexOf(name));
  if (name === "meter") meterPage();
  if (name === "inspect") inspectionPage(lineage);
  if (name === "pool") poolPage();
  if (name === "reference") referencePage();
  if (name === "transfer") transferPage();
  if (name === "fleet") fleetPage();
}

async function loadResearch() {
  if (!studies) {
    byId("research").textContent = "Opening research data…";
    const files = ["meter", "replay", "published", "stopping", "mixture", "transfer", "sensitivity",
      "codec", "transport", "reference", "invariant", "audit", "machine", "fleet", "interference"];
    const data = await Promise.all(files.map(file => fetchJson(`/${file}.json`)));
    studies = Object.fromEntries(files.map((file, index) => [file, data[index]]));
  }
  const buttons = Object.entries(chapters).map(([name, [title]]) => `<button data-chapter="${name}">${title}</button>`);
  byId("research").innerHTML = `
    <div class="studyBanner">
      <div><span>FIELD STUDY &nbsp; / &nbsp; 01</span>
        <h1>What survives aggregation?</h1>
        <p>1,910 public current traces · 378 single-GPU runs · ${studies.fleet.quality.runs} four-GPU runs</p>
      </div>
      <div class="energyGrid" aria-hidden="true">${squares(studies.replay[0].energy)}</div>
    </div>
    <div class="segment" id="chapters">${buttons.join("")}</div>
    <div id="chapter"></div>
    <p class="source">H200 data: <a href="https://huggingface.co/datasets/simgar/h200-power-workload-traces-10MHz_5s">Simone Gargiulo, H200 GPU Power-Draw Workload Traces</a>,
    <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>. Adapted into scale energies, simulated panels and held-out scores.
    <a href="https://arxiv.org/abs/2609.00309">Original paper</a>. Second campaign: <a href="https://doi.org/10.5281/zenodo.23521636">Tom Kimpson, NVIDIA H200 NVL current traces, replication subset</a> (CC BY 4.0), processed into scale measurements and simulated panels. See the accompanying report for the protocol and limitations.</p>`;
  byId("chapters").onclick = event => {
    if (event.target.dataset.chapter) researchPage(event.target.dataset.chapter);
  };
  researchPage(chapter);
}
