import {distance, projectToFirst} from "./registration.mjs";
import {randomStream} from "./data.mjs";

const palette = ["#ff6383", "#a28aff", "#38efce", "#ffb957", "#59baff"];
const expressionColors = ["#343451", "#7545bd", "#e44f94", "#ff9560", "#ffef98"];
const uncertaintyColors = ["#50dfcf", "#7195ff", "#dd7aff", "#ff7657"];

export function populationColor(index) {
  return palette[index] || `hsl(${(index * 137) % 360} 75% 67%)`;
}

export function ramp(stops, value) {
  const offset = Math.min(0.99999, value) * (stops.length - 1);
  const i = Math.floor(offset);
  const first = parseInt(stops[i].slice(1), 16);
  const second = parseInt(stops[i + 1].slice(1), 16);
  const rgb = [16, 8, 0].map(shift => {
    const start = (first >> shift) & 255;
    return Math.round(start + (((second >> shift) & 255) - start) * (offset - i));
  });
  return `rgb(${rgb.join(",")})`;
}

export function buildCloud(prepared, stack, alternative) {
  let maxShift = 0;
  const layers = prepared.map(({section, regions, membership}, i) => {
    const centers = regions.map(region => {
      const point = projectToFirst(stack, i, region);
      const shift = distance(point, projectToFirst(alternative, i, region));
      maxShift = Math.max(maxShift, shift);
      return {...point, shift};
    });
    const points = section.cells.map((cell, index) => ({
      ...projectToFirst(stack, i, cell), cell, region: membership[index], section: i
    }));
    return {points, centers, z: section.z};
  });
  const center = prepared[0].center;
  const span = layers.at(-1).z - layers[0].z;
  let radius = 0;
  for (const layer of layers) {
    for (const point of layer.points) radius = Math.max(radius, distance(point, center));
  }
  return {layers, maxShift, center, span, radius};
}

// Draw samples of the transported regional distributions between planes.
// The offsets come from each source neighborhood, not paired cell identities.
function interpolate(cloud, stack) {
  const random = randomStream(105);
  const slices = [];
  cloud.layers.forEach((layer, i) => {
    const previous = cloud.layers[i - 1];
    if (stack[i]?.valid) {
      for (let step = 1; step < 5; step++) {
        const t = step / 5;
        const points = [];
        for (const point of layer.points) {
          const row = stack[i].plan[point.region];
          if (!row.mass || random() > 0.52) continue;
          let sample = random() * row.mass;
          const link = row.links.find(edge => {
            sample -= edge.weight;
            return sample <= 0;
          });
          const a = layer.centers[point.region];
          const b = previous.centers[link.index];
          points.push({
            origin: point,
            x: point.x + (b.x - a.x) * (1 - t),
            y: point.y + (b.y - a.y) * (1 - t)
          });
        }
        slices.push({points, z: previous.z + (layer.z - previous.z) * t, inferred: true});
      }
    }
    slices.push(layer);
  });
  return slices;
}

export function stylePoints(state) {
  const {cloud, gene, hidden, colors, uncertainty} = state;
  let maximum = 0;
  if (gene >= 0) {
    for (const layer of cloud.layers) {
      for (const {cell} of layer.points) maximum = Math.max(maximum, cell.expression[gene]);
    }
  }
  const stops = uncertainty ? uncertaintyColors : expressionColors;
  const shades = Array.from({length: 64}, (_, i) => ramp(stops, i / 63));
  for (const layer of cloud.layers) {
    for (const point of layer.points) {
      const {cell, region} = point;
      point.visible = !hidden.has(cell.type);
      point.color = colors.get(cell.type);
      if (uncertainty) {
        const fraction = layer.centers[region].shift / (cloud.maxShift || 1);
        point.color = shades[Math.round(63 * fraction)];
      } else if (gene >= 0) {
        let fraction = Math.log1p(cell.expression[gene]) / (Math.log1p(maximum) || 1);
        if (state.data.case && state.data.unit === "spot") fraction = cell.expression[gene] / (maximum || 1);
        point.color = shades[Math.round(63 * fraction)];
      }
    }
  }
  return maximum;
}

function setup(canvas) {
  const width = canvas.clientWidth;
  const height = canvas.clientHeight;
  const dpi = Math.min(2, window.devicePixelRatio);
  if (canvas.width !== Math.round(width * dpi)) canvas.width = Math.round(width * dpi);
  if (canvas.height !== Math.round(height * dpi)) canvas.height = Math.round(height * dpi);
  const ctx = canvas.getContext("2d");
  ctx.setTransform(dpi, 0, 0, dpi, 0, 0);
  ctx.clearRect(0, 0, width, height);
  return {ctx, width, height};
}

export function thumbnail(canvas, layer, cloud) {
  const {ctx, width, height} = setup(canvas);
  const scale = Math.min((width - 8) / 2, (height - 26) / 1.38) / cloud.radius;
  ctx.globalAlpha = 0.83;
  for (const point of layer.points) {
    if (!point.visible) continue;
    ctx.fillStyle = point.color;
    const size = layer.points.length < 1000 ? 2.1 : 0.95;
    ctx.fillRect((point.x - cloud.center.x) * scale + width / 2,
      (point.y - cloud.center.y) * scale + height / 2 - 8, size, size);
  }
}

function drawTrace(ctx, trace) {
  ctx.beginPath();
  for (const point of trace) ctx.lineTo(point.x, point.y);
  ctx.strokeStyle = "#10111c";
  ctx.lineWidth = 5;
  ctx.stroke();
  ctx.setLineDash([4, 4]);
  ctx.strokeStyle = "#8afce4";
  ctx.lineWidth = 2;
  ctx.stroke();
  ctx.setLineDash([]);
  for (const {x, y, weakest} of trace) {
    ctx.beginPath();
    ctx.arc(x, y, 7, 0, Math.PI * 2);
    ctx.strokeStyle = "#0c0d16";
    ctx.lineWidth = 6;
    ctx.stroke();
    ctx.lineWidth = 3;
    ctx.strokeStyle = weakest ? "#ffb453" : "#4affd4";
    ctx.stroke();
  }
}

function backdrop(ctx, width, height) {
  const bg = ctx.createRadialGradient(width / 2, height / 2, 0, width / 2, height / 2, width * 0.57);
  bg.addColorStop(0, "#161427");
  bg.addColorStop(1, "#090a10");
  ctx.fillStyle = bg;
  ctx.fillRect(0, 0, width, height);
  ctx.fillStyle = "#adadff22";
  for (let x = 12; x < width; x += 24) {
    for (let y = 12; y < height; y += 24) ctx.fillRect(x, y, 1.1, 1.1);
  }
}

function guides(ctx, width, height, scale, yaw, pitch) {
  const narrow = width < 550;
  const bottom = height - (narrow ? 80 : 34);
  ctx.lineWidth = 1.5;
  ctx.font = "11px system-ui";
  ctx.textAlign = "center";
  ctx.lineCap = "round";
  const size = Math.pow(10, Math.floor(Math.log10(110 / scale)));
  const length = [5, 2, 1].find(n => n * size * scale <= 110) * size;
  const right = width - 28;
  const left = right - length * scale;
  ctx.strokeStyle = "#c3c5d2";
  ctx.fillStyle = "#d9dbe6";
  ctx.beginPath();
  ctx.moveTo(left, bottom - 4);
  ctx.lineTo(left, bottom);
  ctx.lineTo(right, bottom);
  ctx.lineTo(right, bottom - 4);
  ctx.stroke();
  ctx.fillText(`${Number(length.toPrecision(3))} µm`, (left + right) / 2, bottom - 11);
  const ox = narrow ? 46 : 62;
  const oy = bottom - 18;
  const axes = [
    ["X", "#ff748b", Math.cos(yaw), Math.sin(yaw) * Math.sin(pitch)],
    ["Y", "#57dbc3", -Math.sin(yaw), Math.cos(yaw) * Math.sin(pitch)],
    ["Z", "#9c90ff", 0, -Math.cos(pitch)]
  ];
  ctx.font = "bold 10px system-ui";
  for (const [label, color, x, y] of axes) {
    const norm = Math.hypot(x, y);
    if (norm < 0.04) continue;
    ctx.fillStyle = color;
    ctx.strokeStyle = color;
    ctx.beginPath();
    ctx.moveTo(ox, oy);
    ctx.lineTo(ox + 26 * x / norm, oy + 26 * y / norm);
    ctx.stroke();
    ctx.fillText(label, ox + 36 * x / norm, oy + 36 * y / norm + 3);
  }
  ctx.fillStyle = "#dee1ee";
  ctx.beginPath();
  ctx.arc(ox, oy, 2.7, 0, 2 * Math.PI);
  ctx.fill();
}

function sprite(color) {
  const canvas = document.createElement("canvas");
  canvas.width = canvas.height = 24;
  const ctx = canvas.getContext("2d");
  ctx.fillStyle = color;
  for (const [r, opacity] of [[12, 0.06], [8, 0.13], [5, 0.9]]) {
    ctx.beginPath();
    ctx.arc(12, 12, r, 0, 2 * Math.PI);
    ctx.globalAlpha = opacity;
    ctx.fill();
  }
  return canvas;
}

function drawImage(ctx, state, index, project) {
  const image = state.images[index];
  if (!image || !state.image) return;
  const {x, y, width, height} = state.data.sections[index].image;
  const map = (x, y) => project(projectToFirst(state.stack, index, {x, y}));
  const origin = map(x, y);
  const right = map(x + width, y);
  const bottom = map(x, y + height);
  ctx.save();
  ctx.transform(right.x - origin.x, right.y - origin.y, bottom.x - origin.x, bottom.y - origin.y, origin.x, origin.y);
  ctx.globalAlpha = 0.48;
  ctx.drawImage(image, 0, 0, 1, 1);
  ctx.restore();
}

// Approximate the shadow cast by the next sheet. Use a coarse depth
// envelope so that individual sparse observations do not cast hard shadows.
function frontEdge(layer, project, width, bin) {
  const edge = new Float32Array(Math.ceil(width / bin) + 2).fill(-1e8);
  for (const point of layer.points) {
    if (!point.visible) continue;
    const {x, y} = project(point);
    const i = Math.floor(x / bin) + 1;
    if (i >= 0 && i < edge.length) edge[i] = Math.max(edge[i], y);
  }
  return edge;
}

export class Viewer {
  constructor(canvas, state, inspect) {
    this.canvas = canvas;
    this.state = state;
    this.inspect = inspect;
    this.sprites = new Map();
    this.reset();
    this.bind();
  }

  reset() {
    this.yaw = -0.45;
    this.pitch = 0.325;
    if (this.state.single !== null) {
      this.yaw = 0;
      this.pitch = Math.PI / 2;
    }
    this.offsetX = this.offsetY = 0;
    this.setZoom(1);
  }

  setZoom(value) {
    this.zoom = Math.min(6, Math.max(0.25, value));
    document.getElementById("zoom").textContent = `${Math.round(100 * this.zoom)}%`;
    this.draw();
  }

  draw() {
    if (this.frame) return;
    this.frame = requestAnimationFrame(() => {
      this.frame = null;
      this.render();
    });
  }

  render() {
    const {ctx, width, height} = setup(this.canvas);
    const {single, volume, cloud, spacing, size, selected, stack} = this.state;
    backdrop(ctx, width, height);
    if (!cloud || !width || !height) return;
    const solo = single !== null;
    let layers = cloud.layers;
    if (solo) layers = [layers[single]];
    else if (volume) {
      cloud.volume ??= interpolate(cloud, stack);
      layers = cloud.volume;
    }
    const spots = this.state.data.unit === "spot";
    let baseHeight = solo ? cloud.radius * 1.66 : cloud.radius * 0.51 + cloud.span * 2.94;
    if (spots && !solo) baseHeight = cloud.radius * 1.55;
    const scale = Math.min(width * 0.89 / (2 * cloud.radius), Math.max(height - 143, 40) / baseHeight) * this.zoom;
    const midZ = cloud.layers[0].z + cloud.span / 2;
    const cx = width / 2 + this.offsetX;
    const cy = height / 2 + this.offsetY + 10;
    const cos = Math.cos(this.yaw) * scale;
    const sin = Math.sin(this.yaw) * scale;
    const pitch = Math.sin(this.pitch);
    const exaggeration = spacing * Math.cos(this.pitch) * scale;
    let diameter = Math.min(19, Math.max(3.4, 7.2 * Math.sqrt(scale))) * size;
    if (spots) diameter = Math.max(9, 240 * scale) * size;
    if (volume) diameter *= 0.8;
    this.picks = [];
    const trace = [];
    let marker;
    for (const [index, layer] of layers.entries()) {
      const top = solo ? cy : cy - (layer.z - midZ) * exaggeration;
      const project = point => {
        const x = point.x - cloud.center.x;
        const y = point.y - cloud.center.y;
        return {x: cx + x * cos - y * sin, y: top + (x * sin + y * cos) * pitch};
      };
      const bin = Math.max(4, scale * cloud.radius * 0.028);
      const upper = layers[index + 1];
      let edge;
      let gap;
      if (upper && !volume && pitch > 0.035) {
        edge = frontEdge(upper, project, width, bin);
        gap = (upper.z - layer.z) * exaggeration;
      }
      if (!layer.inferred) drawImage(ctx, this.state, layer.points[0].section, project);
      for (const item of layer.points) {
        const point = item.origin || item;
        if (!point.visible) continue;
        const {x, y} = project(item);
        const route = this.state.route;
        const site = route?.path[point.section];
        const traced = site && !layer.inferred && point.cell.id === site.id;
        if (traced) trace.push({x, y, weakest: site.score === route.score});
        if (x < 0 || x > width || y < 0 || y > height) continue;
        let dot = this.sprites.get(point.color);
        if (!dot) {
          dot = sprite(point.color);
          this.sprites.set(point.color, dot);
        }
        const selectedRegion = point.section === selected?.section && point.region === selected?.region;
        let opacity = 1;
        if (edge) {
          const position = x / bin + 0.5;
          const left = Math.floor(position);
          const fraction = position - left;
          const nextEdge = edge[left] * (1 - fraction) + edge[left + 1] * fraction;
          const exposure = Math.min(1, Math.max(0, (y - nextEdge + gap) / Math.max(1, gap * 0.87)));
          if (exposure < 0.01 && !selectedRegion && !traced) continue;
          opacity = 0.01 + 0.99 * exposure ** 1.4;
        }
        if (volume) {
          const depth = ((point.x - cloud.center.x) * sin + (point.y - cloud.center.y) * cos) / (cloud.radius * scale);
          opacity = 0.45 + 0.35 * depth + 0.2 * (layer.z - cloud.layers[0].z) / cloud.span;
          if (layer.inferred) opacity *= 0.5;
        }
        if (selectedRegion) opacity = 1;
        if (route && !traced && !selectedRegion) opacity *= 0.52;
        if (traced) opacity = 1;
        if (selected && !selectedRegion) opacity *= 0.46;
        ctx.globalAlpha = opacity;
        ctx.drawImage(dot, x - diameter / 2, y - diameter / 2, diameter, diameter);
        if (!layer.inferred && (opacity > 0.09 || selectedRegion)) {
          this.picks.push({x, y, section: point.section, region: point.region});
          if (selectedRegion) marker = project(layer.centers[point.region]);
        }
      }
    }
    ctx.globalAlpha = 1;
    if (trace.length) drawTrace(ctx, trace);
    if (marker) {
      ctx.strokeStyle = "white";
      ctx.lineWidth = 1.7;
      ctx.beginPath();
      ctx.arc(marker.x, marker.y, 16, 0, 2 * Math.PI);
      ctx.stroke();
    }
    guides(ctx, width, height, scale, this.yaw, this.pitch);
  }

  bind() {
    const canvas = this.canvas;
    let drag;
    canvas.onpointerdown = event => {
      canvas.setPointerCapture(event.pointerId);
      drag = {x: event.clientX, y: event.clientY, moved: false,
        pan: this.pan || event.shiftKey || event.button === 1};
    };
    canvas.onpointermove = event => {
      if (!drag) return;
      const dx = event.clientX - drag.x;
      const dy = event.clientY - drag.y;
      if (!drag.moved && Math.hypot(dx, dy) < 3) return;
      drag.moved = true;
      if (drag.pan) {
        this.offsetX += dx;
        this.offsetY += dy;
      } else {
        this.yaw += dx * 0.01;
        this.pitch = Math.max(0, Math.min(Math.PI / 2, this.pitch + dy * 0.008));
      }
      drag.x = event.clientX;
      drag.y = event.clientY;
      this.draw();
    };
    canvas.onpointerup = event => {
      if (drag && !drag.moved) {
        const rect = canvas.getBoundingClientRect();
        const cursor = {x: event.clientX - rect.left, y: event.clientY - rect.top};
        let nearest = 10;
        let hit = null;
        for (const point of this.picks) {
          const d = distance(point, cursor);
          if (d < nearest) {
            hit = {section: point.section, region: point.region};
            nearest = d;
          }
        }
        this.inspect(hit);
      }
      drag = null;
    };
    canvas.onpointercancel = () => { drag = null; };
    canvas.onwheel = event => {
      event.preventDefault();
      this.setZoom(this.zoom * Math.exp(-event.deltaY * 0.0015));
    };
  }
}
