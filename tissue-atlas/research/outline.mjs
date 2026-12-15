import {distance, transform} from "../registration.mjs";

// Rasterize a support envelope around array centers, not physical capture
// disks. Radius 150 µm covers the corners of the 200 µm-pitch unit square.
export function footprint(points, radius = 150, step = 50) {
  const pixels = new Set();
  for (const point of points) {
    const firstX = Math.ceil((point.x - radius) / step);
    const firstY = Math.ceil((point.y - radius) / step);
    const lastX = Math.floor((point.x + radius) / step);
    const lastY = Math.floor((point.y + radius) / step);
    for (let x = firstX; x <= lastX; x++) {
      for (let y = firstY; y <= lastY; y++) {
        if ((point.x - step * x) ** 2 + (point.y - step * y) ** 2 <= radius ** 2) {
          pixels.add(`${x}:${y}`);
        }
      }
    }
  }
  return pixels;
}

export function dice(a, b) {
  let intersection = 0;
  for (const pixel of a) {
    if (b.has(pixel)) intersection++;
  }
  return 2 * intersection / (a.size + b.size);
}

export function outlineAudit(left, right, fit) {
  const reference = footprint(fit.left);
  const results = {};
  for (const [name, model] of Object.entries(fit.fits)) {
    const errors = right.section.landmarks.map(point => {
      const target = left.section.landmarks.find(other => other.id === point.id);
      return distance(transform(model, point), target);
    });
    const squared = errors.reduce((sum, value) => sum + value ** 2, 0);
    results[name] = {
      overlap: dice(reference, footprint(fit.fields[name])),
      rmse: Math.sqrt(squared / errors.length)
    };
  }
  return results;
}
