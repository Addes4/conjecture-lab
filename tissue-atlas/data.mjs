export function randomStream(seed) {
  return () => {
    seed = (1664525 * seed + 1013904223) >>> 0;
    return seed / 4294967296;
  };
}

export function validate(data) {
  const require = (condition, message) => {
    if (!condition) throw new Error(message);
  };
  const label = value => typeof value === "string" && value.trim() && value.length <= 80;
  const coordinate = value => Number.isFinite(value) && Math.abs(value) < 1e8;
  const position = point => coordinate(point.x) && coordinate(point.y);
  require(label(data.name), "Supply a dataset name (1–80 characters).");
  require(Array.isArray(data.genes) && data.genes.length <= 128 && data.genes.every(label)
    && new Set(data.genes).size === data.genes.length, "Use up to 128 distinct gene names in genes.");
  data.heldOut ??= [];
  require(Array.isArray(data.heldOut) && data.heldOut.every(gene => data.genes.includes(gene))
    && new Set(data.heldOut).size === data.heldOut.length, "heldOut must list distinct genes from genes.");
  require(Array.isArray(data.sections) && data.sections.length >= 2 && data.sections.length <= 32,
    "Supply 2–32 consecutive sections.");
  const ids = new Set();
  const types = new Set();
  let total = 0;
  let lastZ = -Infinity;
  for (const section of data.sections) {
    require(label(section.id) && !ids.has(section.id), "Give each section a unique string id.");
    ids.add(section.id);
    require(coordinate(section.z) && section.z > lastZ, "Supply strictly increasing z positions in µm.");
    lastZ = section.z;
    require(Array.isArray(section.cells) && section.cells.length >= 8, `${section.id}: at least 8 cells required.`);
    total += section.cells.length;
    require(total <= 150000, "Use a subset with at most 150,000 cells.");
    const locations = new Set();
    for (const cell of section.cells) {
      require(cell.id === undefined || label(cell.id), `${section.id}: optional cell ids must be strings.`);
      cell.type ??= "Unannotated";
      cell.weight ??= 1;
      require(position(cell) && label(cell.type) && Number.isFinite(cell.weight)
        && cell.weight > 0 && cell.weight <= 1e6, `${section.id}: check cell coordinates, type and weight.`);
      require(Array.isArray(cell.expression) && cell.expression.length === data.genes.length
        && cell.expression.every(value => Number.isFinite(value) && value >= 0 && value <= 1e9),
      `${section.id}: expected one nonnegative expression value per gene in each cell.`);
      locations.add(`${cell.x},${cell.y}`);
      types.add(cell.type);
    }
    require(locations.size >= 3, `${section.id}: insufficient distinct coordinates.`);
    section.landmarks ??= [];
    require(Array.isArray(section.landmarks) && section.landmarks.every(p => position(p) && label(p.id))
      && new Set(section.landmarks.map(p => p.id)).size === section.landmarks.length,
    `${section.id}: landmarks need distinct string ids and x, y coordinates.`);
    if (section.image) {
      const {src, x, y, width, height} = section.image;
      require(typeof src === "string" && /^data:image\/(png|jpeg);base64,/.test(src)
        && [x, y, width, height].every(coordinate) && width > 0 && height > 0,
      `${section.id}: image needs an embedded PNG/JPEG and x, y, width, height in µm.`);
    }
  }
  require(types.size <= 64, "Use at most 64 cell types.");
  return data;
}

const populations = ["Tumor", "Stromal", "T cells", "Macrophages", "Endothelial"];
const signatures = [
  [20, 14, 1, 0, 0, 0, 16],
  [0, 0, 18, 0, 1, 1, 1],
  [0, 0, 0, 18, 1, 0, 0],
  [1, 0, 1, 0, 15, 1, 0],
  [0, 0, 2, 0, 1, 18, 0]
];

function texture(x, y) {
  return Math.sin(11 * x + 3 * y) * Math.cos(y * 9 - x * 2)
    + 0.48 * Math.sin(22 * y - 9 * x) * Math.sin(17 * x - y)
    + 0.27 * Math.sin(x * 48 + y * 6) * Math.cos(35 * y)
    + 0.15 * Math.cos(78 * x - 66 * y);
}

function sampleCell(x, y, depth, random) {
  const angle = Math.atan2(y, x);
  const ripple = texture(x + depth * 0.04, y - depth * 0.035);
  const radius = Math.hypot(x, y) + 0.048 * ripple;
  const edge = 0.92 + 0.093 * Math.sin(angle * 3 + 0.6 + depth * 0.3)
    + 0.072 * Math.cos(angle * 5 - 0.9) - 0.038 * Math.sin(angle * 8 + depth) - 0.08 * depth ** 2;
  if (radius > edge + (random() - 0.5) * 0.07) return;
  const u = x + 0.07 * Math.sin(y * 5 + depth) + 0.035 * ripple;
  const v = y + 0.08 * Math.sin(x * 6) + depth * 0.04;
  const duct = Math.min(Math.hypot(u + 0.6, v - 0.05), Math.hypot(u - 0.36, v + 0.41) * 1.3,
    Math.hypot(u - 0.62, v - 0.35) * 1.8, Math.hypot(u + 0.1, v + 0.14) * 0.85);
  if (duct < 0.085 || (ripple > 1.1 && random() < 0.65)) return;
  const margin = Math.min(
    Math.hypot(u + 0.14, v * 0.85) - 0.49,
    Math.hypot(u - 0.49, v - 0.22) - 0.26,
    Math.hypot(u + 0.58, v + 0.33) - 0.22
  ) + 0.07 * ripple;
  const vessel = Math.abs(y - 0.42 * Math.sin(5 * x + depth * 0.5) + 0.035 * ripple);
  const immune = Math.abs(margin - 0.056) + 0.032 * texture(1.5 * x, y + 0.2);
  let type = 1;
  if (margin < 0 && random() < 0.95) type = 0;
  if ((immune < 0.085 || random() < 0.034) && random() < 0.8) type = 2;
  if (random() < 0.056 + Math.max(0, -ripple) * 0.14) type = 3;
  if ((vessel < 0.032 || duct < 0.11 || random() < 0.016) && random() < 0.86) type = 4;
  const expression = signatures[type].map((mean, gene) => {
    const field = 1 + 0.46 * Math.sin(x * 6 + gene) + 0.3 * Math.cos(y * 5 - gene);
    return Math.floor(random() ** 2 * (mean * field * 2 + 1.5));
  });
  return {type: populations[type], expression};
}

export function demo() {
  const random = randomStream(126);
  const sections = [];
  for (let i = 0; i < 8; i++) {
    const cells = [];
    const depth = (i - 3.5) / 3.5;
    const angle = 0.11 * Math.sin(i * 1.7);
    const move = (x, y) => ({
      x: x * Math.cos(angle) - y * Math.sin(angle) + 42 * Math.sin(i),
      y: x * Math.sin(angle) + y * Math.cos(angle) - 31 * Math.cos(2 * i)
    });
    for (let j = 0; j < 15800; j++) {
      const x = random() * 2.24 - 1.12;
      const y = random() * 2.24 - 1.12;
      const cell = sampleCell(x, y, depth, random);
      if (!cell || (i === 4 && x - 0.5 * y > 0.86)) continue;
      const point = move(x * 530 + depth * 9 * Math.sin(5 * y), y * 376);
      cells.push({...point, ...cell});
    }
    const landmarks = [[-290, 40], [150, -140], [298, 98], [-40, -60]].map(([x, y], index) => ({
      id: `L${index}`, ...move(x + depth * 9 * Math.sin(5 * y / 376), y)
    }));
    sections.push({id: `S0${i + 1}`, z: i * 20, cells, landmarks});
  }
  return validate({
    name: "Breast carcinoma",
    synthetic: true,
    genes: ["EPCAM", "KRT8", "COL1A1", "CD3D", "CD68", "PECAM1", "KRT19"],
    heldOut: ["KRT19"], sections
  });
}
