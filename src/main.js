'use strict';
(() => {
// ═══════════════════════════════════════════════════════════════════════════
//  Constants
// ═══════════════════════════════════════════════════════════════════════════
const TAU = Math.PI * 2;
const G = 1;
const SOFT2 = 4;               // gravitational softening (world units²)
const SIM_RATE = 60;           // simulation time units per real second at 1×
const MAX_SUB_DT = 0.25;       // largest integrator step
const MAX_BODIES = 160;
const MAX_DUST = 12000;
const MAX_ASTEROIDS = 80;
const HEAVY = 5;               // bodies lighter than this don't pull on dust or bend the grid
const M_MIN = 8, M_MAX = 12000, HOLD_MS = 3000;
const LAUNCH_K = 0.022;        // drag distance (world) → velocity
const PRED_DT = 0.5, PRED_STEPS = 1100;
const TRAIL_LEN = 150, TRAIL_EVERY = 1.6;
const SPEEDS = [0.25, 0.5, 1, 2, 4];
const MAX_LENS = 24, MAX_PANELS = 8, MAX_WAVES = 4;

const KINDS = {
  rock:   { name: 'Asteroid' },
  planet: { name: 'Planet' },
  giant:  { name: 'Gas giant' },
  star:   { name: 'Star' },
  hole:   { name: 'Black hole' },
};
function kindOf(m) {
  if (m < 20) return 'rock';
  if (m < 150) return 'planet';
  if (m < 600) return 'giant';
  if (m < 5000) return 'star';
  return 'hole';
}
function radiusOf(m, kind) {
  if (kind === 'star') return 3.4 * Math.cbrt(m) + 24;
  if (kind === 'hole') return 10 + 0.26 * Math.sqrt(m);
  return 4.4 * Math.cbrt(m) + 4;
}
const PLANET_COLORS = [[96,165,214],[86,190,160],[204,122,92],[214,184,134],[132,152,224],[176,204,212],[150,190,110]];
const GIANT_COLORS  = [[218,172,120],[204,142,100],[160,192,214],[226,204,160],[190,160,200]];
const pick = a => a[(Math.random() * a.length) | 0];
function lerp(a, b, t) { return a + (b - a) * t; }
function lerp3(a, b, t) { return [lerp(a[0],b[0],t), lerp(a[1],b[1],t), lerp(a[2],b[2],t)]; }
function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
function starColor(m) {
  const t = clamp((Math.log(m) - Math.log(600)) / (Math.log(5000) - Math.log(600)), 0, 1);
  return t < 0.45 ? lerp3([255,150,82], [255,232,196], t / 0.45) : lerp3([255,232,196], [178,204,255], (t - 0.45) / 0.55);
}
function colorFor(kind, m, prev) {
  if (kind === 'star') return starColor(m);
  if (kind === 'hole') return [255, 180, 110];
  if (prev && kind !== 'rock') return prev;
  if (kind === 'giant') return pick(GIANT_COLORS);
  if (kind === 'planet') return pick(PLANET_COLORS);
  const g = 120 + Math.random() * 40;
  return [g + 10, g, g - 8];
}
const rgba = (c, a) => `rgba(${c[0]|0},${c[1]|0},${c[2]|0},${a})`;
const fmt = n => n >= 1000 ? (n / 1000).toFixed(n >= 10000 ? 0 : 1) + 'k' : String(Math.round(n));

// ═══════════════════════════════════════════════════════════════════════════
//  State
// ═══════════════════════════════════════════════════════════════════════════
let bodies = [], dust = [], effects = [];
let simTime = 0, nextId = 1, accDirty = true;
let paused = false, speedIdx = 2, tool = 'fling', scenario = 'solar';
const store = (() => { try { return window.localStorage; } catch { return null; } })();
const saved = (() => { try { return JSON.parse(store?.getItem('gravity.v2') || '{}'); } catch { return {}; } })();
const settings = Object.assign({ trails: true, grid: true, lensing: true, tilt: true, predict: true, follow: true }, saved.settings || {});
if (saved.tool) tool = saved.tool;
if (saved.scenario) scenario = saved.scenario;
function persist() { try { store?.setItem('gravity.v2', JSON.stringify({ settings, tool, scenario, tutorialDone })); } catch {} }
let tutorialDone = !!saved.tutorialDone;

const cam = { x: 0, y: 0, zoom: 1, tilt: settings.tilt ? 1 : 0 };
let W = 0, H = 0, DPR = 1;
// Resolution scale: stepped down when frames run long, back up when there is headroom.
let quality = 1, frameEMA = 16.7, perfT = 0, slowFor = 0, fastFor = 0;
function adaptQuality(ms, now) {
  frameEMA += (Math.min(ms, 100) - frameEMA) * 0.08;
  if (now - perfT < 500) return;
  perfT = now;
  if (frameEMA > 24) { slowFor++; fastFor = 0; } else if (frameEMA < 13) { fastFor++; slowFor = 0; } else { slowFor = fastFor = 0; }
  if (slowFor >= 2 && quality > 0.5) { quality = Math.max(0.5, quality * 0.8); slowFor = 0; resize(); }
  else if (fastFor >= 8 && quality < 1) { quality = Math.min(1, quality * 1.15); fastFor = 0; resize(); }
}

// `look` lets a scenario give a body a planet's appearance at a realistic (small) mass.
// Real planets are tiny next to their star, which is what keeps solar systems stable.
function makeBody(x, y, vx, vy, m, color, look) {
  const kind = look?.kind || kindOf(m);
  return { id: nextId++, x, y, vx, vy, ax: 0, ay: 0, m, kind, r: look?.r || radiusOf(m, kind),
           color: color || colorFor(kind, m), trail: [], lastTrail: -1e9, dead: false, spin: Math.random() * TAU };
}
function addBody(b) {
  if (bodies.length < MAX_BODIES) { bodies.push(b); accDirty = true; if (b.asteroid) asteroidCount++; }
  return b;
}
function addDust(x, y, vx, vy, c = 0) { if (dust.length < MAX_DUST) dust.push({ x, y, vx, vy, ax: 0, ay: 0, c, dead: false }); }

// ═══════════════════════════════════════════════════════════════════════════
//  Physics: velocity-Verlet (kick-drift-kick), symplectic so orbits stay put
// ═══════════════════════════════════════════════════════════════════════════
// Bodies heavy enough to matter for dust, the grid and the gravity well.
// Asteroids are far too light to visibly pull on anything, so skipping them keeps
// thousands of dust grains cheap.
let heavy = [];
function refreshHeavy() { heavy = bodies.filter(b => b.m >= HEAVY); }

function computeAcc() {
  refreshHeavy();
  const n = bodies.length;
  for (let i = 0; i < n; i++) { bodies[i].ax = 0; bodies[i].ay = 0; }
  for (let i = 0; i < n; i++) {
    const a = bodies[i];
    for (let j = i + 1; j < n; j++) {
      const b = bodies[j];
      const dx = b.x - a.x, dy = b.y - a.y;
      const d2 = dx * dx + dy * dy + SOFT2;
      const inv = G / (d2 * Math.sqrt(d2));
      a.ax += b.m * inv * dx; a.ay += b.m * inv * dy;
      b.ax -= a.m * inv * dx; b.ay -= a.m * inv * dy;
    }
  }
}

// Dust is massless and feels only heavy bodies, so it can take a coarser step
// than the planets without its orbits drifting visibly. That halves its cost.
function computeDustAcc() {
  for (let k = 0; k < dust.length; k++) {
    const p = dust[k];
    let ax = 0, ay = 0;
    for (let i = 0; i < heavy.length; i++) {
      const b = heavy[i];
      const dx = b.x - p.x, dy = b.y - p.y;
      const r2 = dx * dx + dy * dy;
      if (r2 < b.r * b.r) { p.dead = true; break; }
      const d2 = r2 + SOFT2;
      const inv = G * b.m / (d2 * Math.sqrt(d2));
      ax += inv * dx; ay += inv * dy;
    }
    p.ax = ax; p.ay = ay;
  }
}

function step(dt) {
  if (accDirty) { computeAcc(); accDirty = false; }
  const h = dt * 0.5;
  for (const b of bodies) { b.vx += b.ax * h; b.vy += b.ay * h; b.x += b.vx * dt; b.y += b.vy * dt; }
  computeAcc();
  for (const b of bodies) { b.vx += b.ax * h; b.vy += b.ay * h; }
  inspiral(dt);
  simTime += dt;
  collide();
}

function stepDust(dt) {
  if (!dust.length) return;
  const h = dt * 0.5;
  for (const p of dust) { p.vx += p.ax * h; p.vy += p.ay * h; p.x += p.vx * dt; p.y += p.vy * dt; }
  computeDustAcc();
  for (const p of dust) { p.vx += p.ax * h; p.vy += p.ay * h; }
}

// ── Gravitational waves ──────────────────────────────────────────────────────
// Two black holes radiate orbital energy as gravitational waves, so a pair spirals
// in faster and faster (the damping grows as 1/r⁴, like the real thing) and merges.
const GW_K = 1.2e-5, GW_RANGE = 700;
let chirpAt = 0;
function inspiral(dt) {
  let holes = null;
  for (const b of bodies) if (b.kind === 'hole') (holes ||= []).push(b);
  if (!holes || holes.length < 2) return;
  for (let i = 0; i < holes.length; i++) for (let j = i + 1; j < holes.length; j++) {
    const a = holes[i], b = holes[j];
    const dx = b.x - a.x, dy = b.y - a.y, r = Math.hypot(dx, dy);
    if (r > GW_RANGE) continue;
    const M = a.m + b.m;
    const f = Math.min(0.2, GW_K * a.m * b.m * M / (r * r * r * r) * dt);
    const rvx = a.vx - b.vx, rvy = a.vy - b.vy;
    a.vx -= rvx * f * b.m / M; a.vy -= rvy * f * b.m / M;   // momentum is conserved
    b.vx += rvx * f * a.m / M; b.vy += rvy * f * a.m / M;
    // As they close in, the pair "chirps": faint ripples, closer together each time.
    const now = performance.now() / 1000;
    if (r < 340 && now - chirpAt > Math.max(0.16, r / 340 * 0.9)) {
      chirpAt = now;
      emitWave((a.x * a.m + b.x * b.m) / M, (a.y * a.m + b.y * b.m) / M, { amp: 3 + 5 * (1 - r / 340), color: 0.12 + 0.25 * (1 - r / 340), life: 1.6, width: 26, tail: 90, chirp: true });
    }
  }
}

let waves = [];
function emitWave(x, y, o = {}) {
  const w = { x, y, t: o.delay ? -o.delay : 0, life: o.life ?? 3.2, speed: o.speed ?? 430, amp: o.amp ?? 14,
              width: o.width ?? 42, tail: o.tail ?? 260, color: o.color ?? 1, phase: Math.random(), chirp: !!o.chirp };
  waves.push(w);
  if (waves.length > 10) { const i = waves.findIndex(v => v.chirp); waves.splice(i >= 0 ? i : 0, 1); }
  return w;
}
function emitMergerWaves(x, y, strength) {
  waves = waves.filter(w => !w.chirp);
  const k = clamp(strength, 0.35, 1);
  emitWave(x, y, { amp: 22 * k, color: 1.0 * k, width: 46, tail: 300, life: 3.6 });
  emitWave(x, y, { amp: 14 * k, color: 0.7 * k, width: 38, tail: 230, life: 3.4, delay: 0.25 });
  emitWave(x, y, { amp: 8 * k, color: 0.45 * k, width: 30, tail: 170, life: 3.0, delay: 0.5 });
}
function updateWaves(dtReal) {
  if (!waves.length) return;
  if (!paused) for (const w of waves) w.t += dtReal;
  waves = waves.filter(w => w.t < w.life);
  if (paused) return;
  // The passing wave really does shove the dust in and out.
  for (const w of waves) {
    if (w.t <= 0 || w.chirp) continue;
    const R = w.speed * w.t, fade = (1 - w.t / w.life) ** 2, band = w.width * 1.6;
    const kick = w.amp * 0.05 * fade * dtReal * 60;
    for (const p of dust) {
      const dx = p.x - w.x, dy = p.y - w.y, d = Math.hypot(dx, dy) + 1e-3, u = d - R;
      if (u > band || u < -band * 2) continue;
      const push = kick * Math.exp(-(u * u) / (w.width * w.width)) * Math.sin(u * 6.2832 / (w.width * 1.7));
      p.vx += dx / d * push; p.vy += dy / d * push;
    }
  }
}
const waveData = { a: new Float32Array(MAX_WAVES * 4), b: new Float32Array(MAX_WAVES * 4), n: 0 };
function collectWaves() {
  waveData.n = 0; waveData.a.fill(0); waveData.b.fill(0);
  const live = waves.filter(w => w.t > 0).sort((u, v) => (v.chirp ? 0 : 1) - (u.chirp ? 0 : 1) || v.amp - u.amp).slice(0, MAX_WAVES);
  for (const w of live) {
    const c = project(w.x, w.y);   // centred on the hole, down in its gravity well
    const fade = (1 - w.t / w.life) ** 2, z = cam.zoom * DPR, i = waveData.n * 4;
    waveData.a[i] = c.x * DPR; waveData.a[i + 1] = c.y * DPR; waveData.a[i + 2] = w.speed * w.t * z;
    waveData.a[i + 3] = w.amp * fade * Math.sqrt(cam.zoom) * DPR;
    waveData.b[i] = w.width * Math.max(0.5, cam.zoom) * DPR; waveData.b[i + 1] = w.tail * Math.max(0.5, cam.zoom) * DPR;
    waveData.b[i + 2] = w.phase; waveData.b[i + 3] = w.color * fade;
    waveData.n++;
  }
  return waveData;
}

function collide() {
  let changed = false;
  const n = bodies.length;
  for (let i = 0; i < n; i++) {
    const a = bodies[i]; if (a.dead) continue;
    for (let j = i + 1; j < n; j++) {
      const b = bodies[j]; if (b.dead) continue;
      const dx = b.x - a.x, dy = b.y - a.y;
      const lim = (a.r + b.r) * 0.75;
      if (dx * dx + dy * dy < lim * lim) {
        if (a.m >= b.m) merge(a, b); else merge(b, a);
        changed = true;
        if (a.dead) break;
      }
    }
  }
  const far = 25000;
  for (const b of bodies) if (!b.dead && (Math.abs(b.x - cam.x) > far || Math.abs(b.y - cam.y) > far)) { b.dead = true; changed = true; }
  if (changed) { bodies = bodies.filter(b => !b.dead); accDirty = true; asteroidCount = bodies.reduce((n, b) => n + (b.asteroid ? 1 : 0), 0); }
  const dfar = 9000;
  let dd = false;
  for (const p of dust) if (p.dead || Math.abs(p.x - cam.x) > dfar || Math.abs(p.y - cam.y) > dfar) { p.dead = true; dd = true; }
  if (dd) dust = dust.filter(p => !p.dead);
}

function merge(a, b) {
  const m = a.m + b.m;
  const rvx = a.vx - b.vx, rvy = a.vy - b.vy;
  const relv2 = rvx * rvx + rvy * rvy;
  const mu = a.m * b.m / m;
  // contact point on the surface of the bigger body
  let nx = b.x - a.x, ny = b.y - a.y; const nl = Math.hypot(nx, ny) || 1; nx /= nl; ny /= nl;
  const cx = a.x + nx * a.r, cy = a.y + ny * a.r;

  a.x = (a.x * a.m + b.x * b.m) / m; a.y = (a.y * a.m + b.y * b.m) / m;
  a.vx = (a.vx * a.m + b.vx * b.m) / m; a.vy = (a.vy * a.m + b.vy * b.m) / m;
  const oldKind = a.kind;
  if (oldKind === 'hole' && b.kind === 'hole') {
    emitMergerWaves(a.x, a.y, 4 * Math.min(a.m, m - a.m) / m * 1.2);
    effects.push({ x: a.x, y: a.y, t: 0, life: 1.6, r: 140, color: [220, 200, 255] });
    toast('Black holes merged · gravitational waves');
  }
  const order = ['rock', 'planet', 'giant', 'star', 'hole'];
  const massKind = kindOf(m);
  a.m = m;
  // Grow by combined volume; jump to the new class's size only when the class changes.
  if (order.indexOf(massKind) > order.indexOf(a.kind)) { a.kind = massKind; a.r = Math.max(radiusOf(m, massKind), a.r); }
  else if (a.kind === 'hole') a.r = radiusOf(m, 'hole');
  else a.r = Math.cbrt(a.r ** 3 + b.r ** 3);
  if (a.kind !== oldKind || a.kind === 'star') a.color = colorFor(a.kind, m, a.kind === oldKind ? a.color : null);
  b.dead = true;

  const big = a.kind !== oldKind;
  effects.push({ x: cx, y: cy, t: 0, life: big ? 1.2 : 0.7, r: Math.max(b.r * 3, 14) * (big ? 2.5 : 1), color: a.kind === 'hole' ? [255,190,120] : b.color });
  if (big) toast(`${KINDS[oldKind].name} became a ${KINDS[a.kind].name.toLowerCase()}`);

  // Impact debris: energetic collisions between solid bodies throw out dust
  if (a.kind !== 'hole' && b.m > 2) {
    const E = 0.5 * mu * relv2;
    const count = Math.min(40, Math.floor(E * 0.12), MAX_DUST - dust.length);
    const vrel = Math.sqrt(relv2);
    for (let k = 0; k < count; k++) {
      const ang = Math.atan2(ny, nx) + (Math.random() - 0.5) * 2.4;
      const sp = vrel * (0.25 + Math.random() * 0.55) + Math.sqrt(G * a.m / (a.r * 1.3)) * 0.4;
      const ex = Math.cos(ang), ey = Math.sin(ang);
      addDust(a.x + ex * a.r * 1.25, a.y + ey * a.r * 1.25, a.vx + ex * sp, a.vy + ey * sp, 2);
    }
  }
}

function dominant(x, y, minMass = 0, exclude = null) {
  let best = null, bs = 0;
  for (const b of bodies) {
    if (b === exclude || b.m <= minMass) continue;
    const dx = b.x - x, dy = b.y - y;
    const s = b.m / (dx * dx + dy * dy + 1);
    if (s > bs) { bs = s; best = b; }
  }
  return best;
}

function circularVelocity(x, y, att, m, dir = 1) {
  const rx = x - att.x, ry = y - att.y;
  const r = Math.hypot(rx, ry) || 1;
  const vc = Math.sqrt(G * (att.m + m) / r);
  return { vx: att.vx + (-ry / r) * vc * dir, vy: att.vy + (rx / r) * vc * dir };
}

// ═══════════════════════════════════════════════════════════════════════════
//  Scenarios
// ═══════════════════════════════════════════════════════════════════════════
function orbiter(att, r, m, angle = Math.random() * TAU, dir = 1, color, look) {
  const x = att.x + Math.cos(angle) * r, y = att.y + Math.sin(angle) * r;
  const v = circularVelocity(x, y, att, m, dir);
  return makeBody(x, y, v.vx, v.vy, m, color, look);
}
// Small rocky bodies that ride along with dust: visible, collidable, but too light
// to disturb anything they orbit.
let asteroidCount = 0;
function addAsteroid(x, y, vx, vy) {
  if (asteroidCount >= MAX_ASTEROIDS || bodies.length >= MAX_BODIES) return null;
  const g = 112 + Math.random() * 56, warm = Math.random() * 18;
  const b = makeBody(x, y, vx, vy, 0.4 + Math.random() * 1.2, [g + warm, g + warm * 0.5, g - 6], { kind: 'rock', r: 3.5 + Math.random() * 4 });
  b.asteroid = true;
  return addBody(b);
}
function asteroidRing(att, r0, r1, count, dir = 1) {
  for (let i = 0; i < count; i++) {
    const r = lerp(r0, r1, Math.random()), a = Math.random() * TAU;
    const x = att.x + Math.cos(a) * r, y = att.y + Math.sin(a) * r;
    const v = circularVelocity(x, y, att, 0, dir);
    addAsteroid(x, y, v.vx, v.vy);
  }
}

function dustRing(att, r0, r1, count, c = 0, dir = 1, jitter = 0.02) {
  for (let i = 0; i < count; i++) {
    const r = Math.sqrt(lerp(r0 * r0, r1 * r1, Math.random()));
    const a = Math.random() * TAU;
    const x = att.x + Math.cos(a) * r, y = att.y + Math.sin(a) * r;
    const v = circularVelocity(x, y, att, 0, dir);
    const j = 1 + (Math.random() - 0.5) * jitter;
    addDust(x, y, att.vx + (v.vx - att.vx) * j, att.vy + (v.vy - att.vy) * j, c);
  }
}

const SCENES = {
  solar: {
    name: 'Solar system', desc: 'A sun, four planets, two moons and an asteroid belt', fit: 480,
    build() {
      // Planets are light next to the sun and spaced over 4 mutual Hill radii apart,
      // moons sit within a third of their planet's Hill sphere: a system that lasts.
      const sun = addBody(makeBody(0, 0, 0, 0, 4500, [255,228,176], { kind: 'star', r: 34 }));
      addBody(orbiter(sun, 75, 1, undefined, 1, [150,140,130], { kind: 'rock', r: 4 }));
      addBody(orbiter(sun, 120, 3, undefined, 1, [214,184,134], { kind: 'planet', r: 6 }));
      const p3 = addBody(orbiter(sun, 210, 30, undefined, 1, [96,165,214], { kind: 'planet', r: 7 }));
      addBody(orbiter(p3, 9, 0.2, undefined, 1, [170,166,160], { kind: 'rock', r: 2 }));
      dustRing(sun, 275, 312, 380, 0);
      asteroidRing(sun, 280, 306, 14);
      const g = addBody(orbiter(sun, 465, 60, undefined, 1, [218,172,120], { kind: 'giant', r: 13 }));
      addBody(orbiter(g, 24, 0.4, undefined, 1, [180,176,170], { kind: 'rock', r: 3 }));
    },
  },
  binary: {
    name: 'Binary stars', desc: 'Two suns dancing, with planets circling both', fit: 600,
    build() {
      const m = 800, d = 160, v = Math.sqrt(G * m / (2 * d));
      const a = addBody(makeBody(-d / 2, 0, 0, -v, m, null, { kind: 'star', r: 26 }));
      const b = addBody(makeBody(d / 2, 0, 0, v, m * 0.999, null, { kind: 'star', r: 26 }));
      const bary = { x: 0, y: 0, vx: 0, vy: 0, m: a.m + b.m };
      addBody(orbiter(bary, 430, 2, undefined, 1, [96,190,160], { kind: 'planet', r: 6 }));
      addBody(orbiter(bary, 590, 6, undefined, 1, [204,122,92], { kind: 'planet', r: 9 }));
      dustRing(bary, 480, 530, 220, 0);
    },
  },
  figure8: {
    name: 'Figure eight', desc: 'Three equal suns chasing each other on one path', fit: 220,
    build() {
      const m = 900, L = 150, s = Math.sqrt(G * m / L);
      const x1 = -0.97000436 * L, y1 = 0.24308753 * L;
      const v3x = -0.93240737 * s, v3y = -0.86473146 * s;
      addBody(makeBody(x1, y1, -v3x / 2, -v3y / 2, m, [255,170,100], { kind: 'star', r: 24 }));
      addBody(makeBody(-x1, -y1, -v3x / 2, -v3y / 2, m, [255,232,196], { kind: 'star', r: 24 }));
      addBody(makeBody(0, 0, v3x, v3y, m, [178,204,255], { kind: 'star', r: 24 }));
    },
  },
  blackhole: {
    name: 'Black hole', desc: 'An accretion disk that bends the stars behind it', fit: 480,
    build() {
      const bh = addBody(makeBody(0, 0, 0, 0, 9000));
      dustRing(bh, 70, 360, 1800, 1, 1, 0.03);
      asteroidRing(bh, 140, 340, 12);
      addBody(orbiter(bh, 470, 1100, undefined, 1, null, { kind: 'star', r: 28 }));
    },
  },
  merger: {
    name: 'Black hole merger', desc: 'Two black holes spiral in and collide, sending out gravitational waves', fit: 420,
    build() {
      const m = 5000, d = 300, v = Math.sqrt(G * m / (2 * d));
      const a = addBody(makeBody(-d / 2, 0, 0, -v, m));
      const b = addBody(makeBody(d / 2, 0, 0, v, m));
      dustRing(a, 34, 100, 500, 1, 1);
      dustRing(b, 34, 100, 500, 3, 1);
      const bary = { x: 0, y: 0, vx: 0, vy: 0, m: 2 * m };
      dustRing(bary, 330, 520, 900, 2, 1, 0.03);
    },
  },
  galaxies: {
    name: 'Galaxy collision', desc: 'Two spinning galaxies fall into each other', fit: 600,
    build() {
      const a = addBody(makeBody(-430, -150, 0.75, 0.32, 6000));
      const b = addBody(makeBody(430, 150, -0.75, -0.32, 6000));
      dustRing(a, 34, 230, 1300, 1, 1);
      dustRing(b, 34, 230, 1300, 3, -1);
    },
  },
  rings: {
    name: 'Ringed giant', desc: 'Shepherd moons carving gaps in a ring', fit: 200,
    build() {
      const p = addBody(makeBody(0, 0, 0, 0, 560, [226,204,160], { kind: 'giant', r: 22 }));
      dustRing(p, 42, 70, 900, 0, 1, 0.004);
      dustRing(p, 82, 112, 1100, 0, 1, 0.004);
      asteroidRing(p, 88, 108, 6);
      addBody(orbiter(p, 76, 2.4, 0));
      addBody(orbiter(p, 150, 9, 2));
    },
  },
  empty: { name: 'Empty space', desc: 'A blank canvas', fit: 400, build() {} },
};

function loadScene(id, announce = false) {
  if (!SCENES[id]) id = 'solar';
  scenario = id; persist();
  bodies = []; dust = []; effects = []; waves = []; simTime = 0; accDirty = true; asteroidCount = 0;
  SCENES[id].build();
  // Zero the net momentum so the whole system doesn't drift off screen.
  let px = 0, py = 0, mt = 0;
  for (const b of bodies) { px += b.m * b.vx; py += b.m * b.vy; mt += b.m; }
  if (mt > 0) { const vx = px / mt, vy = py / mt; for (const b of bodies) { b.vx -= vx; b.vy -= vy; } for (const p of dust) { p.vx -= vx; p.vy -= vy; } }
  cam.x = 0; cam.y = 0;
  cam.zoom = clamp(Math.min(W, H - 140) * 0.5 / SCENES[id].fit, 0.2, 3);
  sceneButtons.forEach(btn => btn.classList.toggle('current', btn.dataset.scene === id));
  if (announce) toast(SCENES[id].name);
}

// ═══════════════════════════════════════════════════════════════════════════
//  Camera / projection (top-down ↔ tilted "rubber sheet" view)
// ═══════════════════════════════════════════════════════════════════════════
const DEPTH_K = 2.6, DEPTH_CAP = 150;
function wellDepth(wx, wy) {
  if (cam.tilt < 0.01) return 0;
  let s = 0;
  for (const b of heavy) {
    const dx = b.x - wx, dy = b.y - wy, c = b.r * 1.5 + 25;
    s += b.m / Math.sqrt(dx * dx + dy * dy + c * c);
  }
  return Math.min(DEPTH_CAP, s * DEPTH_K) * cam.zoom * cam.tilt;
}
function project(wx, wy, depth = true) {
  const t = cam.tilt, squish = 1 - 0.52 * t, persp = 0.3 * t;
  const vx = (wx - cam.x) * cam.zoom, vy = (wy - cam.y) * cam.zoom * squish;
  const s = Math.max(0.35, 1 + vy / (H * 0.5) * persp);
  return { x: W * 0.5 + vx * s, y: H * 0.5 + vy + (depth ? wellDepth(wx, wy) : 0), s };
}
function unproject(sx, sy) {
  const t = cam.tilt, squish = 1 - 0.52 * t, persp = 0.3 * t;
  const vy = sy - H * 0.5;
  const s = Math.max(0.35, 1 + vy / (H * 0.5) * persp);
  return { x: (sx - W * 0.5) / s / cam.zoom + cam.x, y: vy / squish / cam.zoom + cam.y };
}
function zoomAt(sx, sy, factor) {
  const before = unproject(sx, sy);
  cam.zoom = clamp(cam.zoom * factor, 0.12, 5);
  const after = unproject(sx, sy);
  cam.x += before.x - after.x; cam.y += before.y - after.y;
}

// Camera follow: glide toward the heaviest body. Bodies within 60% of the heaviest
// count together (binary stars, the figure eight), so the camera holds their shared
// centre of mass instead of jumping between near-equal twins.
function followCamera(dtReal) {
  if (!settings.follow || !bodies.length || pan) return;
  let max = 0;
  for (const b of bodies) if (b.m > max) max = b.m;
  let x = 0, y = 0, m = 0;
  for (const b of bodies) if (b.m >= max * 0.6) { x += b.x * b.m; y += b.y * b.m; m += b.m; }
  const k = 1 - Math.exp(-dtReal * 3.5);
  cam.x += (x / m - cam.x) * k; cam.y += (y / m - cam.y) * k;
}
function setFollow(on, announce = true) {
  if (settings.follow === on) return;
  settings.follow = on; persist(); syncToggle('follow');
  if (announce) toast(on ? 'Following the largest body' : 'Camera follow off');
}

// ═══════════════════════════════════════════════════════════════════════════
//  Canvas setup
// ═══════════════════════════════════════════════════════════════════════════
const glCanvas = document.getElementById('gl');
const scene = document.createElement('canvas');
const ctx = scene.getContext('2d');
let gfx = null;   // WebGL renderer, or null for the 2D fallback

function resize() {
  W = window.innerWidth; H = window.innerHeight;
  const raw = Math.min(window.devicePixelRatio || 1, 2);
  DPR = Math.max(0.6, Math.min(raw, Math.sqrt(4.2e6 / (W * H))) * quality);
  const pw = Math.round(W * DPR), ph = Math.round(H * DPR);
  scene.width = pw; scene.height = ph;
  if (gfx) { glCanvas.width = pw; glCanvas.height = ph; gfx.resize(pw, ph); }
}

// ═══════════════════════════════════════════════════════════════════════════
//  Procedural starfield + nebula textures (tileable)
// ═══════════════════════════════════════════════════════════════════════════
function rand(seed) { let s = seed >>> 0; return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

function makeStarTexture(size = 1024) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const g = c.getContext('2d');
  g.fillStyle = '#000'; g.fillRect(0, 0, size, size);
  const R = rand(7);
  const temps = [[170,196,255],[210,224,255],[255,250,240],[255,236,200],[255,204,150]];
  const plot = (x, y, fn) => { for (const ox of [-size, 0, size]) for (const oy of [-size, 0, size]) { const px = x + ox, py = y + oy; if (px > -20 && px < size + 20 && py > -20 && py < size + 20) fn(px, py); } };
  for (let i = 0; i < 2600; i++) {
    const x = R() * size, y = R() * size;
    const big = R();
    const col = temps[(R() * temps.length) | 0];
    const mag = Math.pow(R(), 3.2);
    if (big > 0.994) {
      plot(x, y, (px, py) => {
        const r = 7 + R() * 6;
        const gr = g.createRadialGradient(px, py, 0, px, py, r);
        gr.addColorStop(0, rgba([255,255,255], 0.95)); gr.addColorStop(0.12, rgba(col, 0.55)); gr.addColorStop(1, rgba(col, 0));
        g.fillStyle = gr; g.beginPath(); g.arc(px, py, r, 0, TAU); g.fill();
        g.fillStyle = rgba(col, 0.25); g.fillRect(px - r * 1.4, py - 0.5, r * 2.8, 1); g.fillRect(px - 0.5, py - r * 1.4, 1, r * 2.8);
      });
    } else {
      const a = 0.25 + mag * 0.75, r = 0.5 + mag * 1.1;
      plot(x, y, (px, py) => { g.fillStyle = rgba(col, a); g.beginPath(); g.arc(px, py, r, 0, TAU); g.fill(); });
    }
  }
  return c;
}
function makeNebulaTexture(size = 512) {
  const c = document.createElement('canvas'); c.width = c.height = size;
  const g = c.getContext('2d');
  g.fillStyle = '#000'; g.fillRect(0, 0, size, size);
  const R = rand(31);
  const hues = [[40,90,110],[30,60,120],[120,60,50],[70,40,90],[20,80,90]];
  g.globalCompositeOperation = 'lighter';
  for (let i = 0; i < 70; i++) {
    const x = R() * size, y = R() * size, r = 40 + R() * 150, col = hues[(R() * hues.length) | 0], a = 0.04 + R() * 0.07;
    for (const ox of [-size, 0, size]) for (const oy of [-size, 0, size]) {
      const px = x + ox, py = y + oy;
      if (px + r < 0 || px - r > size || py + r < 0 || py - r > size) continue;
      const gr = g.createRadialGradient(px, py, 0, px, py, r);
      gr.addColorStop(0, rgba(col, a)); gr.addColorStop(1, rgba(col, 0));
      g.fillStyle = gr; g.fillRect(px - r, py - r, r * 2, r * 2);
    }
  }
  return c;
}

// ═══════════════════════════════════════════════════════════════════════════
//  WebGL compositor: gravitational lensing + liquid-glass panels
// ═══════════════════════════════════════════════════════════════════════════
const VERT = `attribute vec2 aPos; void main(){ gl_Position = vec4(aPos, 0.0, 1.0); }`;
const FRAG = `
precision highp float;
uniform vec2 uRes;
uniform float uDpr;
uniform sampler2D uStars, uNeb, uScene;
uniform vec2 uPan;
uniform vec4 uLens[${MAX_LENS}];
uniform int uLensN;
uniform vec4 uRect[${MAX_PANELS}];
uniform vec4 uRectP[${MAX_PANELS}];
uniform int uRectN;
uniform vec4 uWave[${MAX_WAVES}];   // centre x, y, radius, ripple amplitude (device px)
uniform vec4 uWaveB[${MAX_WAVES}];  // ring width, tail length (px), hue phase, colour strength
uniform int uWaveN;
uniform float uSquish;
uniform float uTime;

vec3 starsAt(vec2 q) {
  vec2 c = q / uDpr;
  vec3 s = texture2D(uStars, (c + uPan * 0.22) / 1024.0).rgb;
  mat2 rot = mat2(0.8, -0.6, 0.6, 0.8);
  s += 0.6 * texture2D(uStars, (rot * (c * 1.7) + uPan * 0.1 + 517.0) / 1024.0).rgb;
  vec3 n = texture2D(uNeb, (c + uPan * 0.05) / 1500.0).rgb * 1.3;
  return n + s;
}

// Thin-lens deflection: every mass shifts the apparent position of the stars behind it.
vec3 lensAt(vec2 p) {
  vec2 off = vec2(0.0); float hole = 0.0;
  for (int i = 0; i < ${MAX_LENS}; i++) {
    if (i >= uLensN) break;
    vec4 L = uLens[i];
    vec2 d = p - L.xy;
    float r2 = dot(d, d) + 1.0;
    off += (L.z * L.z) * d / r2;
    if (L.w > 0.0) hole = max(hole, 1.0 - smoothstep(L.w * 0.9, L.w * 1.08, sqrt(r2)));
  }
  return vec3(off, hole);
}

vec3 hue(float h) { return clamp(abs(mod(h * 6.0 + vec3(0.0, 4.0, 2.0), 6.0) - 3.0) - 1.0, 0.0, 1.0); }

// Gravitational waves from merging black holes: an expanding ripple that shoves
// everything behind it in and out radially, trailing a band of shifting colour.
vec2 waveAt(vec2 p, out vec3 wc) {
  vec2 off = vec2(0.0); wc = vec3(0.0);
  for (int i = 0; i < ${MAX_WAVES}; i++) {
    if (i >= uWaveN) break;
    vec4 A = uWave[i]; vec4 B = uWaveB[i];
    vec2 d = p - A.xy; d.y /= uSquish;               // rings lie flat in the tilted plane
    float r = length(d) + 1e-3;
    float u = r - A.z;                                // > 0 ahead of the front, < 0 behind it
    float w = B.x, tail = B.y;
    float env = u > 0.0 ? exp(-(u * u) / (w * w)) : exp(u / tail);
    if (env < 0.003) continue;
    vec2 dir = d / r; dir.y *= uSquish;
    float k = 6.2831853 / (w * 1.7);
    off += dir * A.w * env * sin(u * k);
    float cm = u > 0.0 ? exp(-(u * u) / (w * w * 0.35)) : exp(u / (tail * 0.4));
    float ang = atan(d.y, d.x);
    vec3 c = hue(fract(ang / 6.2831853 * 2.0 + u / (tail * 0.45) - uTime * 0.35 + B.z));
    wc += c * cm * B.w * (0.6 + 0.4 * sin(u * k * 0.5 - uTime * 4.0));
  }
  return off;
}

vec3 comp(vec2 p, vec3 lz) {
  vec3 wc;
  vec2 wo = waveAt(p, wc);
  vec3 bg = starsAt(p - lz.xy - wo) * (1.0 - lz.z);
  vec4 sc = texture2D(uScene, clamp((p - wo) / uRes, 0.0, 1.0));
  return bg * (1.0 - sc.a) + sc.rgb + wc * 0.42;
}

float sdBox(vec2 p, vec4 R, float r) {
  vec2 c = R.xy + R.zw * 0.5;
  vec2 q = abs(p - c) - R.zw * 0.5 + r;
  return length(max(q, 0.0)) + min(max(q.x, q.y), 0.0) - r;
}

// ── Liquid glass, ported from the liquid-glass skill (effects/edge-refraction, MIT) ──
// Rim refraction from refract.frag: near the rim, light is pulled in from just outside
// the edge, compressed and split into RGB fringes, and the centre is slightly magnified.
void glassGeom(vec2 p, float d, vec4 R, float rad, float lens, out vec2 n, out float bend, out vec2 at, out vec2 ca) {
  float e = uDpr;
  n = vec2(sdBox(p + vec2(e, 0.0), R, rad) - sdBox(p - vec2(e, 0.0), R, rad),
           sdBox(p + vec2(0.0, e), R, rad) - sdBox(p - vec2(0.0, e), R, rad));
  n = n / (length(n) + 1e-6);
  float rim = min(min(R.z, R.w) * 0.5, (lens > 0.5 ? 20.0 : 26.0) * uDpr);
  float t = clamp(1.0 + d / rim, 0.0, 1.0);      // 1 at the edge, 0 deeper than the rim
  bend = t * t * t;
  float strength = lens > 0.5 ? 1.15 : 1.0;
  float mag = lens > 0.5 ? 0.16 : 0.05;
  vec2 c = R.xy + R.zw * 0.5;
  at = c + (p - c) * (1.0 - mag * strength) + n * bend * rim * 1.4 * strength;
  ca = n * bend * 3.0 * strength * uDpr;
}

// Chrome edge light from chromeedge.frag: a 1.5px rim lit from one direction and coloured
// along the edge like a prism, its bloom, a faint echo on the far side, and soft spectral
// bands in the corner the light faces so the pane reads as thick, domed glass.
const float LIGHT = -0.68;   // light direction, radians: 0 = up, clockwise
const float PI = 3.14159265;
vec3 lerpStop(float t, float a, float b, vec4 ca, vec4 cb) {
  vec4 c = mix(ca, cb, clamp((t - a) / (b - a), 0.0, 1.0));
  return c.rgb * c.a;
}
vec3 streak(float t) {
  vec4 B0 = vec4(0.27, 0.47, 1.0, 0.0), B1 = vec4(0.27, 0.47, 1.0, 0.95), B2 = vec4(0.63, 0.78, 1.0, 1.0);
  vec4 Wh = vec4(1.0), Y = vec4(1.0, 0.93, 0.78, 1.0), O1 = vec4(1.0, 0.63, 0.31, 0.95), O0 = vec4(1.0, 0.47, 0.24, 0.0);
  if (t < -16.0) return vec3(0.0);
  if (t < -9.0)  return lerpStop(t, -16.0, -9.0, B0, B1);
  if (t < -5.0)  return lerpStop(t, -9.0, -5.0, B1, B2);
  if (t < -2.0)  return lerpStop(t, -5.0, -2.0, B2, Wh);
  if (t <  1.0)  return Wh.rgb;
  if (t <  4.0)  return lerpStop(t, 1.0, 4.0, Wh, Y);
  if (t <  8.0)  return lerpStop(t, 4.0, 8.0, Y, O1);
  if (t < 16.0)  return lerpStop(t, 8.0, 16.0, O1, O0);
  return vec3(0.0);
}
vec3 echoStreak(float t) {
  vec4 Z = vec4(0.43, 0.59, 1.0, 0.0), B = vec4(0.43, 0.59, 1.0, 0.55), Wh = vec4(1.0, 1.0, 1.0, 0.8);
  vec4 O = vec4(1.0, 0.71, 0.43, 0.55), OZ = vec4(1.0, 0.71, 0.43, 0.0);
  if (t < 152.0 || t > 198.0) return vec3(0.0);
  if (t < 170.0) return lerpStop(t, 152.0, 170.0, Z, B);
  if (t < 175.0) return lerpStop(t, 170.0, 175.0, B, Wh);
  if (t < 180.0) return lerpStop(t, 175.0, 180.0, Wh, O);
  return lerpStop(t, 180.0, 198.0, O, OZ);
}
vec3 spectrum(float u) {
  vec3 c = mix(vec3(1.0), vec3(0.49, 0.65, 1.0), smoothstep(0.0, 0.35, u));
  c = mix(c, vec3(0.62, 0.5, 1.0), smoothstep(0.3, 0.65, u));
  return mix(c, vec3(1.0, 0.68, 0.42), smoothstep(0.6, 1.0, u));
}
vec3 chromeEdge(vec2 p, float d, vec4 R, float k, float echo) {
  vec2 h = R.zw * 0.5 / uDpr;
  vec2 v = (p - (R.xy + R.zw * 0.5)) / uDpr;
  float dd = d / uDpr;
  float angDeg = degrees(atan(v.x / h.x, -v.y / h.y));
  float t = mod(angDeg - degrees(LIGHT) + 180.0, 360.0) - 180.0;
  vec3 rim = streak(t) + echo * echoStreak(mod(t, 360.0));
  float dr = dd + 0.75;
  float ring = 1.0 - smoothstep(0.75, 1.35, abs(dr));
  float bloom = exp(-pow((dr + 0.75) / 3.2, 2.0)) * 0.32;
  vec3 col = rim * (ring + bloom);
  float s = -dd, depth = 5.0 * k + 1.0;
  if (s > 0.0 && s < depth + 1.0) {
    float w = 0.0;
    for (int i = 0; i < 4; i++) {
      vec2 sgn = vec2((i == 1 || i == 2) ? 1.0 : -1.0, i < 2 ? -1.0 : 1.0);
      float a = atan(sgn.x, -sgn.y) - LIGHT;
      float facing = pow(max(0.0, cos(a)), 8.0) + 0.3 * echo * pow(max(0.0, cos(a - PI)), 12.0);
      float dist = length(v - sgn * h);
      float mask = dist < 26.0 * k ? mix(1.0, 0.75, dist / (26.0 * k))
                                   : mix(0.75, 0.0, clamp((dist - 26.0 * k) / (64.0 * k), 0.0, 1.0));
      w += facing * mask;
    }
    w = min(w, 1.0);
    float u = clamp(s / depth, 0.0, 1.0);
    vec3 b = spectrum(u) * exp(-3.0 * u) * (1.0 - smoothstep(0.75, 1.0, u)) * 0.8;
    col = 1.0 - (1.0 - col) * (1.0 - b * w);
  }
  return clamp(col, 0.0, 1.0);
}

vec3 glassFinish(vec3 col, vec2 p, float d, vec4 R, vec4 P, float lens, float bend) {
  col = lens > 0.5 ? mix(col, vec3(1.0), 0.06) * 1.05 : mix(col, vec3(0.018, 0.022, 0.035), P.w);
  col += bend * 0.05;
  float k = lens > 0.5 ? 0.45 : clamp(min(R.z, R.w) / uDpr / 110.0, 0.45, 1.0);
  vec3 edge = chromeEdge(p, d, R, k, 0.85) * (lens > 0.5 ? 1.0 : 0.85);
  return 1.0 - (1.0 - col) * (1.0 - edge);      // screen blend
}

vec3 blur3(vec2 q, vec3 lz) {
  vec2 o1 = vec2(1.8, 0.8) * uDpr, o2 = vec2(-0.8, 1.8) * uDpr;
  return (comp(q, lz) + comp(q + o1, lz) + comp(q - o2, lz) + comp(q - o1, lz) + comp(q + o2, lz)) * 0.2;
}

vec3 layer0(vec2 p, vec3 lz) {
  vec3 col = comp(p, lz);
  for (int i = 0; i < ${MAX_PANELS}; i++) {
    if (i >= uRectN) break;
    vec4 R = uRect[i]; vec4 P = uRectP[i];
    if (P.z > 0.5 || P.y < 0.01) continue;
    float d = sdBox(p, R, P.x);
    float sd = sdBox(p - vec2(0.0, 6.0 * uDpr), R, P.x);
    if (sd > 0.0) col *= 1.0 - 0.3 * P.y * exp(-sd / (16.0 * uDpr));
    if (d < 1.0 * uDpr) {
      vec2 n, at, ca; float bend;
      glassGeom(p, d, R, P.x, 0.0, n, bend, at, ca);
      vec3 g = vec3(blur3(at + ca, lz).r, blur3(at, lz).g, blur3(at - ca, lz).b);
      g = glassFinish(g, p, d, R, P, 0.0, bend);
      col = mix(col, g, clamp(0.5 - d / uDpr, 0.0, 1.0) * P.y);
    }
  }
  return col;
}

void main() {
  vec2 p = vec2(gl_FragCoord.x, uRes.y - gl_FragCoord.y);
  vec3 lz = lensAt(p);
  vec3 col = layer0(p, lz);
  // A second, thicker lens floating on top (the dock selector) refracts the glass beneath it.
  for (int i = 0; i < ${MAX_PANELS}; i++) {
    if (i >= uRectN) break;
    vec4 R = uRect[i]; vec4 P = uRectP[i];
    if (P.z < 0.5 || P.y < 0.01) continue;
    float d = sdBox(p, R, P.x);
    if (d < 1.0 * uDpr) {
      vec2 n, at, ca; float bend;
      glassGeom(p, d, R, P.x, 1.0, n, bend, at, ca);
      vec3 g = vec3(layer0(at + ca, lz).r, layer0(at, lz).g, layer0(at - ca, lz).b);
      g = glassFinish(g, p, d, R, P, 1.0, bend);
      col = mix(col, g, clamp(0.5 - d / uDpr, 0.0, 1.0) * P.y);
    }
  }
  vec2 uv = p / uRes - 0.5;
  col *= 1.0 - 0.35 * smoothstep(0.35, 0.95, length(uv * vec2(uRes.x / uRes.y, 1.0)) * 0.9);
  // Soft-knee tone map so stacked additive glows (stars, flashes, disks) roll off instead of clipping.
  vec3 over = max(col - 0.8, 0.0);
  col = min(col, 0.8) + 0.2 * (1.0 - exp(-over / 0.2));
  gl_FragColor = vec4(col, 1.0);
}`;

function createGL() {
  const gl = glCanvas.getContext('webgl', { antialias: false, alpha: false, premultipliedAlpha: false, powerPreference: 'high-performance' });
  if (!gl) return null;
  const sh = (type, src) => { const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) { console.warn(gl.getShaderInfoLog(s)); return null; } return s; };
  const vs = sh(gl.VERTEX_SHADER, VERT), fs = sh(gl.FRAGMENT_SHADER, FRAG);
  if (!vs || !fs) return null;
  const prog = gl.createProgram(); gl.attachShader(prog, vs); gl.attachShader(prog, fs); gl.linkProgram(prog);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) { console.warn(gl.getProgramInfoLog(prog)); return null; }
  gl.useProgram(prog);
  const buf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1,-1, 3,-1, -1,3]), gl.STATIC_DRAW);
  const loc = gl.getAttribLocation(prog, 'aPos'); gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);
  const U = n => gl.getUniformLocation(prog, n);
  const u = { res: U('uRes'), dpr: U('uDpr'), stars: U('uStars'), neb: U('uNeb'), scene: U('uScene'), pan: U('uPan'),
              lens: U('uLens'), lensN: U('uLensN'), rect: U('uRect'), rectP: U('uRectP'), rectN: U('uRectN'),
              wave: U('uWave'), waveB: U('uWaveB'), waveN: U('uWaveN'), squish: U('uSquish'), time: U('uTime') };
  const tex = (unit, src, mip) => {
    const t = gl.createTexture(); gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t);
    gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL, unit === 2);
    if (src) gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, src);
    if (mip) { gl.generateMipmap(gl.TEXTURE_2D); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT); }
    else { gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE); }
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
    return t;
  };
  tex(0, makeStarTexture(), true);
  tex(1, makeNebulaTexture(), true);
  const sceneTex = tex(2, null, false);
  gl.uniform1i(u.stars, 0); gl.uniform1i(u.neb, 1); gl.uniform1i(u.scene, 2);
  const lensArr = new Float32Array(MAX_LENS * 4), rectArr = new Float32Array(MAX_PANELS * 4), rectP = new Float32Array(MAX_PANELS * 4);
  return {
    gl,
    resize(pw, ph) { gl.viewport(0, 0, pw, ph); },
    draw(lenses, panels, waves) {
      gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, sceneTex);
      gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL, true);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, scene);
      gl.uniform2f(u.res, glCanvas.width, glCanvas.height);
      gl.uniform1f(u.dpr, DPR);
      gl.uniform2f(u.pan, cam.x * 0.6 * Math.sqrt(cam.zoom), cam.y * 0.6 * Math.sqrt(cam.zoom));
      lensArr.fill(0); lensArr.set(lenses.data.subarray(0, lenses.n * 4));
      gl.uniform4fv(u.lens, lensArr); gl.uniform1i(u.lensN, lenses.n);
      rectArr.fill(0); rectP.fill(0);
      rectArr.set(panels.rect.subarray(0, panels.n * 4)); rectP.set(panels.p.subarray(0, panels.n * 4));
      gl.uniform4fv(u.rect, rectArr); gl.uniform4fv(u.rectP, rectP); gl.uniform1i(u.rectN, panels.n);
      gl.uniform4fv(u.wave, waves.a); gl.uniform4fv(u.waveB, waves.b); gl.uniform1i(u.waveN, waves.n);
      gl.uniform1f(u.squish, 1 - 0.52 * cam.tilt); gl.uniform1f(u.time, performance.now() / 1000 % 1000);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    },
  };
}

// Panels: read the live geometry of every [data-glass] element each frame so CSS
// transitions (sheets opening, the dock lens sliding) drive the shader directly.
const glassEls = [...document.querySelectorAll('[data-glass]')];
const panelData = { rect: new Float32Array(MAX_PANELS * 4), p: new Float32Array(MAX_PANELS * 4), n: 0 };
function collectPanels() {
  let n = 0;
  for (const el of glassEls) {
    if (n >= MAX_PANELS) break;
    const cs = getComputedStyle(el);
    const op = parseFloat(cs.opacity);
    if (op < 0.01 || cs.visibility === 'hidden' || cs.display === 'none') continue;
    const r = el.getBoundingClientRect();
    if (r.width < 2 || r.height < 2) continue;
    const rad = Math.min(parseFloat(cs.borderTopLeftRadius) || 0, r.width / 2, r.height / 2);
    const i = n * 4;
    panelData.rect[i] = r.left * DPR; panelData.rect[i + 1] = r.top * DPR; panelData.rect[i + 2] = r.width * DPR; panelData.rect[i + 3] = r.height * DPR;
    panelData.p[i] = rad * DPR; panelData.p[i + 1] = op; panelData.p[i + 2] = el.dataset.glass === 'lens' ? 1 : 0; panelData.p[i + 3] = parseFloat(el.dataset.tint || '0.35');
    n++;
  }
  panelData.n = n;
  return panelData;
}

const lensData = { data: new Float32Array(MAX_LENS * 4), n: 0 };
function collectLenses() {
  lensData.n = 0;
  if (!settings.lensing) return lensData;
  const sorted = bodies.filter(b => b.m >= 150).sort((a, b) => b.m - a.m).slice(0, MAX_LENS);
  for (const b of sorted) {
    const p = project(b.x, b.y);
    const scale = cam.zoom * p.s;
    const rE = (b.kind === 'hole' ? 1.55 : 0.32) * Math.sqrt(b.m) * scale;
    if (rE < 0.6) continue;
    const i = lensData.n * 4;
    lensData.data[i] = p.x * DPR; lensData.data[i + 1] = p.y * DPR; lensData.data[i + 2] = rE * DPR;
    lensData.data[i + 3] = b.kind === 'hole' ? b.r * scale * DPR : 0;
    lensData.n++;
  }
  return lensData;
}

// ═══════════════════════════════════════════════════════════════════════════
//  2D scene drawing (bodies, trails, dust, spacetime grid, aim preview)
// ═══════════════════════════════════════════════════════════════════════════
function niceStep(raw) {
  const p = Math.pow(10, Math.floor(Math.log10(raw)));
  const m = raw / p;
  return (m < 1.5 ? 1 : m < 3.5 ? 2.5 : m < 7.5 ? 5 : 10) * p;
}

function drawGrid() {
  const corners = [unproject(0, 0), unproject(W, 0), unproject(0, H), unproject(W, H)];
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (const c of corners) { x0 = Math.min(x0, c.x); x1 = Math.max(x1, c.x); y0 = Math.min(y0, c.y); y1 = Math.max(y1, c.y); }
  const step = niceStep(34 / cam.zoom);
  const padY = (DEPTH_CAP / cam.zoom) * cam.tilt + step * 2;
  x0 = Math.floor((x0 - step * 2) / step) * step; x1 = Math.ceil((x1 + step * 2) / step) * step;
  y0 = Math.floor((y0 - step * 2) / step) * step; y1 = Math.ceil((y1 + padY) / step) * step;
  const cols = Math.min(160, Math.round((x1 - x0) / step)), rows = Math.min(160, Math.round((y1 - y0) / step));
  const t = cam.tilt, pinchK = 1.7 * (1 - t);
  const n = heavy.length;
  const PX = new Float32Array((cols + 1) * (rows + 1)), PY = new Float32Array((cols + 1) * (rows + 1));
  const squish = 1 - 0.52 * t, persp = 0.3 * t;
  for (let r = 0; r <= rows; r++) {
    for (let c = 0; c <= cols; c++) {
      let wx = x0 + c * step, wy = y0 + r * step;
      let dx = 0, dy = 0, depth = 0;
      for (let i = 0; i < n; i++) {
        const b = heavy[i];
        const ex = b.x - wx, ey = b.y - wy;
        const d = Math.sqrt(ex * ex + ey * ey) + 0.001;
        if (pinchK > 0) { const pull = Math.min(d * 0.6, b.m * pinchK / (d + 30)); dx += ex / d * pull; dy += ey / d * pull; }
        if (t > 0) { const cc = b.r * 1.5 + 25; depth += b.m / Math.sqrt(d * d + cc * cc); }
      }
      wx += dx; wy += dy;
      const vx = (wx - cam.x) * cam.zoom, vy = (wy - cam.y) * cam.zoom * squish;
      const s = Math.max(0.35, 1 + vy / (H * 0.5) * persp);
      const k = r * (cols + 1) + c;
      PX[k] = W * 0.5 + vx * s;
      PY[k] = H * 0.5 + vy + Math.min(DEPTH_CAP, depth * DEPTH_K) * cam.zoom * t;
    }
  }
  ctx.lineWidth = 1;
  ctx.strokeStyle = 'rgba(170, 192, 235, 0.075)';
  ctx.beginPath();
  for (let r = 0; r <= rows; r++) { const o = r * (cols + 1); ctx.moveTo(PX[o], PY[o]); for (let c = 1; c <= cols; c++) ctx.lineTo(PX[o + c], PY[o + c]); }
  for (let c = 0; c <= cols; c++) { ctx.moveTo(PX[c], PY[c]); for (let r = 1; r <= rows; r++) { const k = r * (cols + 1) + c; ctx.lineTo(PX[k], PY[k]); } }
  ctx.stroke();
}

function drawTrails() {
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  for (const b of bodies) {
    const tr = b.trail; const n = tr.length / 2; if (n < 2) continue;
    const pts = new Array(n);
    for (let i = 0; i < n; i++) pts[i] = project(tr[i * 2], tr[i * 2 + 1]);
    const head = project(b.x, b.y);
    const segs = 6;
    ctx.lineWidth = b.kind === 'rock' ? 1 : 1.6;
    for (let s = 0; s < segs; s++) {
      const a = Math.floor(s * (n - 1) / segs), z = Math.floor((s + 1) * (n - 1) / segs);
      ctx.strokeStyle = rgba(b.kind === 'hole' ? [255,200,150] : b.color, 0.05 + 0.4 * ((s + 1) / segs) ** 1.6);
      ctx.beginPath(); ctx.moveTo(pts[a].x, pts[a].y);
      for (let i = a + 1; i <= z; i++) ctx.lineTo(pts[i].x, pts[i].y);
      if (s === segs - 1) ctx.lineTo(head.x, head.y);
      ctx.stroke();
    }
  }
}

const DUST_COLORS = ['rgba(255,226,190,0.8)', 'rgba(255,196,140,0.85)', 'rgba(220,226,240,0.8)', 'rgba(150,200,255,0.85)'];
function drawDust() {
  ctx.globalCompositeOperation = 'lighter';
  ctx.lineWidth = 1.4; ctx.lineCap = 'round';
  const k = 0.9 * cam.zoom;
  for (let c = 0; c < DUST_COLORS.length; c++) {
    ctx.strokeStyle = DUST_COLORS[c];
    ctx.beginPath();
    for (const p of dust) {
      if (p.c !== c) continue;
      const a = project(p.x, p.y);
      if (a.x < -10 || a.x > W + 10 || a.y < -10 || a.y > H + 10) continue;
      let dx = p.vx * k * a.s, dy = p.vy * k * a.s * (1 - 0.52 * cam.tilt);
      const l = Math.hypot(dx, dy); if (l > 6) { dx *= 6 / l; dy *= 6 / l; }
      ctx.moveTo(a.x, a.y); ctx.lineTo(a.x - dx - 0.01, a.y - dy);
    }
    ctx.stroke();
  }
  ctx.globalCompositeOperation = 'source-over';
}

function lightDirFor(b) {
  let best = null, bs = 0;
  for (const s of bodies) {
    if (s === b || s.kind !== 'star') continue;
    const dx = s.x - b.x, dy = s.y - b.y; const v = s.m / (dx * dx + dy * dy + 1);
    if (v > bs) { bs = v; best = s; }
  }
  if (!best) return { x: -0.6, y: -0.8 };
  const pb = project(b.x, b.y), ps = project(best.x, best.y);
  const dx = ps.x - pb.x, dy = ps.y - pb.y, l = Math.hypot(dx, dy) || 1;
  return { x: dx / l, y: dy / l };
}

function drawBody(b, sx, sy, R, time, ghost = 1) {
  const c = b.color;
  if (b.kind === 'star') {
    ctx.globalCompositeOperation = 'lighter';
    let g = ctx.createRadialGradient(sx, sy, R * 0.6, sx, sy, R * 6);
    g.addColorStop(0, rgba(c, 0.32 * ghost)); g.addColorStop(0.25, rgba(c, 0.09 * ghost)); g.addColorStop(1, rgba(c, 0));
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(sx, sy, R * 6, 0, TAU); ctx.fill();
    ctx.globalCompositeOperation = 'source-over';
    g = ctx.createRadialGradient(sx, sy, 0, sx, sy, R);
    g.addColorStop(0, rgba([255,255,255], ghost)); g.addColorStop(0.55, rgba(lerp3([255,255,255], c, 0.5), ghost)); g.addColorStop(1, rgba(c, ghost));
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(sx, sy, R, 0, TAU); ctx.fill();
    return;
  }
  if (b.kind === 'hole') {
    const squash = 1 - 0.62 * cam.tilt;
    ctx.save(); ctx.translate(sx, sy); ctx.scale(1, squash);
    ctx.globalCompositeOperation = 'lighter';
    const g = ctx.createRadialGradient(0, 0, R * 1.3, 0, 0, R * 3.6);
    g.addColorStop(0, `rgba(255,236,200,${0.85 * ghost})`); g.addColorStop(0.25, `rgba(255,170,90,${0.55 * ghost})`); g.addColorStop(1, 'rgba(160,60,20,0)');
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(0, 0, R * 3.6, 0, TAU); ctx.arc(0, 0, R * 1.3, 0, TAU, true); ctx.fill();
    ctx.lineWidth = R * 0.25;
    for (let k = 0; k < 5; k++) {
      const a0 = time * (0.9 + k * 0.17) + k * 1.3;
      ctx.strokeStyle = `rgba(255,${200 + k * 10},${150 + k * 15},${0.12 * ghost})`;
      ctx.beginPath(); ctx.arc(0, 0, R * (1.7 + k * 0.38), a0, a0 + 1.6 + k * 0.2); ctx.stroke();
    }
    ctx.globalCompositeOperation = 'source-over';
    ctx.restore();
    ctx.fillStyle = `rgba(0,0,0,${ghost})`; ctx.beginPath(); ctx.arc(sx, sy, R, 0, TAU); ctx.fill();
    ctx.strokeStyle = `rgba(255,226,190,${0.85 * ghost})`; ctx.lineWidth = Math.max(1, R * 0.1);
    ctx.beginPath(); ctx.arc(sx, sy, R * 1.08, 0, TAU); ctx.stroke();
    return;
  }
  // rocky / planet / giant: sphere lit by the brightest nearby star
  const L = lightDirFor(b);
  ctx.save();
  ctx.globalAlpha = ghost;
  ctx.beginPath(); ctx.arc(sx, sy, R, 0, TAU); ctx.clip();
  let g = ctx.createRadialGradient(sx + L.x * R * 0.5, sy + L.y * R * 0.5, R * 0.05, sx, sy, R * 1.1);
  g.addColorStop(0, rgba(lerp3(c, [255,255,255], 0.35), 1)); g.addColorStop(0.6, rgba(c, 1)); g.addColorStop(1, rgba(lerp3(c, [0,0,0], 0.4), 1));
  ctx.fillStyle = g; ctx.fillRect(sx - R, sy - R, R * 2, R * 2);
  if (b.kind === 'giant') {
    ctx.fillStyle = rgba(lerp3(c, [60,30,10], 0.35), 0.35);
    for (let k = -2; k <= 2; k++) ctx.fillRect(sx - R, sy + k * R * 0.36 - R * 0.07 + Math.sin(b.spin + k) * R * 0.04, R * 2, R * (0.1 + 0.05 * ((k + 5) % 2)));
  }
  g = ctx.createLinearGradient(sx + L.x * R, sy + L.y * R, sx - L.x * R, sy - L.y * R);
  g.addColorStop(0, 'rgba(0,0,0,0)'); g.addColorStop(0.45, 'rgba(0,0,0,0.05)'); g.addColorStop(0.75, 'rgba(2,3,8,0.72)'); g.addColorStop(1, 'rgba(2,3,8,0.9)');
  ctx.fillStyle = g; ctx.fillRect(sx - R, sy - R, R * 2, R * 2);
  ctx.restore();
  if (b.kind !== 'rock' && R > 3) {
    ctx.strokeStyle = rgba(lerp3(c, [255,255,255], 0.4), 0.35 * ghost); ctx.lineWidth = Math.max(1, R * 0.12);
    ctx.beginPath(); ctx.arc(sx, sy, R + ctx.lineWidth * 0.3, Math.atan2(L.y, L.x) - 1.3, Math.atan2(L.y, L.x) + 1.3); ctx.stroke();
  }
}

function drawBodies(time) {
  const list = bodies.map(b => ({ b, p: project(b.x, b.y) })).sort((u, v) => u.b.y - v.b.y);
  for (const { b, p } of list) {
    const R = Math.max(1.4, b.r * cam.zoom * p.s);
    if (p.x < -R * 7 || p.x > W + R * 7 || p.y < -R * 7 || p.y > H + R * 7) continue;
    drawBody(b, p.x, p.y, R, time);
  }
}

function drawEffects(dtReal) {
  ctx.globalCompositeOperation = 'lighter';
  for (const e of effects) {
    e.t += dtReal;
    const k = e.t / e.life; if (k >= 1) continue;
    const p = project(e.x, e.y);
    const r = e.r * cam.zoom * (0.3 + Math.sqrt(k) * 1.2);
    const a = (1 - k) * (1 - k);
    const g = ctx.createRadialGradient(p.x, p.y, 0, p.x, p.y, r);
    g.addColorStop(0, rgba([255,255,255], 0.6 * a)); g.addColorStop(0.3, rgba(e.color, 0.35 * a)); g.addColorStop(1, rgba(e.color, 0));
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(p.x, p.y, r, 0, TAU); ctx.fill();
    ctx.strokeStyle = rgba(e.color, 0.5 * a); ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.ellipse(p.x, p.y, r * 1.1, r * 1.1 * (1 - 0.52 * cam.tilt), 0, 0, TAU); ctx.stroke();
  }
  ctx.globalCompositeOperation = 'source-over';
  effects = effects.filter(e => e.t < e.life);
}

// ═══════════════════════════════════════════════════════════════════════════
//  Aiming: trajectory prediction + orbit readout
// ═══════════════════════════════════════════════════════════════════════════
let aim = null;     // { sx0, sy0, sx, sy, wx, wy, t0, mass, dragging }
let spray = null;   // { sx, sy }
let prediction = null;

function aimMass(a, now) {
  if (!a.dragging) a.mass = M_MIN * Math.pow(M_MAX / M_MIN, Math.min(1, (now - a.t0) / HOLD_MS));
  return a.mass;
}
function aimVelocity(a) {
  const att = dominant(a.wx, a.wy, a.mass);
  const w1 = unproject(a.sx, a.sy);
  const dx = w1.x - a.wx, dy = w1.y - a.wy;
  if (tool === 'orbit' && att) {
    const rx = a.wx - att.x, ry = a.wy - att.y;
    const tang = -ry * dx + rx * dy;   // which way the finger is pushing around the attractor
    const v = circularVelocity(a.wx, a.wy, att, a.mass, a.dragging && tang < 0 ? -1 : 1);
    return { vx: v.vx, vy: v.vy, att };
  }
  return { vx: (att ? att.vx : 0) + dx * LAUNCH_K, vy: (att ? att.vy : 0) + dy * LAUNCH_K, att };
}

function predict(nb) {
  const src = bodies.filter(b => !b.asteroid);   // asteroids barely pull and would slow the forecast
  const n = src.length + 1, k = n - 1;
  const X = new Float64Array(n), Y = new Float64Array(n), VX = new Float64Array(n), VY = new Float64Array(n),
        M = new Float64Array(n), R = new Float64Array(n), AX = new Float64Array(n), AY = new Float64Array(n);
  src.forEach((b, i) => { X[i] = b.x; Y[i] = b.y; VX[i] = b.vx; VY[i] = b.vy; M[i] = b.m; R[i] = b.r; });
  X[k] = nb.x; Y[k] = nb.y; VX[k] = nb.vx; VY[k] = nb.vy; M[k] = nb.m; R[k] = nb.r;
  const acc = () => {
    AX.fill(0); AY.fill(0);
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      const dx = X[j] - X[i], dy = Y[j] - Y[i], d2 = dx * dx + dy * dy + SOFT2, inv = G / (d2 * Math.sqrt(d2));
      AX[i] += M[j] * inv * dx; AY[i] += M[j] * inv * dy; AX[j] -= M[i] * inv * dx; AY[j] -= M[i] * inv * dy;
    }
  };
  const pts = [X[k], Y[k]];
  let impact = null, hit = null;
  const dt = PRED_DT, h = dt / 2;
  const steps = n > 40 ? PRED_STEPS / 2 : PRED_STEPS;
  acc();
  for (let s = 1; s <= steps; s++) {
    for (let i = 0; i < n; i++) { VX[i] += AX[i] * h; VY[i] += AY[i] * h; X[i] += VX[i] * dt; Y[i] += VY[i] * dt; }
    acc();
    for (let i = 0; i < n; i++) { VX[i] += AX[i] * h; VY[i] += AY[i] * h; }
    for (let j = 0; j < k; j++) {
      const dx = X[j] - X[k], dy = Y[j] - Y[k], lim = (R[j] + R[k]) * 0.75;
      if (dx * dx + dy * dy < lim * lim) { impact = { x: X[k], y: Y[k], t: s * dt }; hit = src[j]; break; }
    }
    if (s % 3 === 0) pts.push(X[k], Y[k]);
    if (impact) { pts.push(X[k], Y[k]); break; }
  }
  return { pts, impact, hit };
}

function orbitInfo(nb, att) {
  if (!att) return null;
  const mu = G * (att.m + nb.m);
  const rx = nb.x - att.x, ry = nb.y - att.y, vx = nb.vx - att.vx, vy = nb.vy - att.vy;
  const r = Math.hypot(rx, ry), v2 = vx * vx + vy * vy;
  const E = v2 / 2 - mu / r;
  const hmom = rx * vy - ry * vx;
  const e = Math.sqrt(Math.max(0, 1 + 2 * E * hmom * hmom / (mu * mu)));
  if (E >= 0) return { bound: false, e, att };
  const a = -mu / (2 * E);
  return { bound: true, e, a, peri: a * (1 - e), apo: a * (1 + e), period: TAU * Math.sqrt(a * a * a / mu), att };
}

function drawAim(now, time) {
  if (!aim) { prediction = null; return; }
  const m = aimMass(aim, now);
  const kind = kindOf(m);
  const r = radiusOf(m, kind);
  const v = aimVelocity(aim);
  const ghost = { x: aim.wx, y: aim.wy, vx: v.vx, vy: v.vy, m, r, kind, color: aim.color[kind] };
  const p0 = project(aim.wx, aim.wy);
  const R = Math.max(2, r * cam.zoom * p0.s);

  if (settings.predict) {
    prediction = predict(ghost);
    const pts = prediction.pts, n = pts.length / 2;
    const col = kind === 'hole' ? [255,200,150] : ghost.color;
    for (let i = 1; i < n; i++) {
      const q = project(pts[i * 2], pts[i * 2 + 1]);
      const fade = 1 - i / n;
      ctx.fillStyle = rgba(col, 0.15 + 0.7 * fade);
      ctx.beginPath(); ctx.arc(q.x, q.y, 1.1 + fade * 1.1, 0, TAU); ctx.fill();
    }
    if (prediction.impact) {
      const q = project(prediction.impact.x, prediction.impact.y);
      ctx.strokeStyle = 'rgba(255,122,107,0.9)'; ctx.lineWidth = 2;
      const s = 6;
      ctx.beginPath(); ctx.moveTo(q.x - s, q.y - s); ctx.lineTo(q.x + s, q.y + s); ctx.moveTo(q.x + s, q.y - s); ctx.lineTo(q.x - s, q.y + s); ctx.stroke();
    }
  } else prediction = null;

  // Ghost body, plus a ring that fills as mass grows toward the next class
  drawBody(ghost, p0.x, p0.y, R, time, 0.75);
  const frac = Math.min(1, (now - aim.t0) / HOLD_MS);
  ctx.strokeStyle = 'rgba(255,255,255,0.18)'; ctx.lineWidth = 2;
  ctx.beginPath(); ctx.arc(p0.x, p0.y, R + 10, 0, TAU); ctx.stroke();
  ctx.strokeStyle = 'rgba(255,181,71,0.9)';
  ctx.beginPath(); ctx.arc(p0.x, p0.y, R + 10, -Math.PI / 2, -Math.PI / 2 + TAU * frac); ctx.stroke();

  if (aim.dragging && tool === 'fling') {
    const dx = aim.sx - p0.x, dy = aim.sy - p0.y, l = Math.hypot(dx, dy);
    if (l > 4) {
      ctx.strokeStyle = 'rgba(255,255,255,0.55)'; ctx.lineWidth = 1.5; ctx.setLineDash([4, 5]);
      ctx.beginPath(); ctx.moveTo(p0.x + dx / l * (R + 14), p0.y + dy / l * (R + 14)); ctx.lineTo(aim.sx, aim.sy); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = 'rgba(255,255,255,0.8)'; ctx.beginPath(); ctx.arc(aim.sx, aim.sy, 4, 0, TAU); ctx.fill();
    }
  }
  if (tool === 'orbit' && v.att) {
    const ap = project(v.att.x, v.att.y);
    ctx.strokeStyle = 'rgba(255,255,255,0.14)'; ctx.lineWidth = 1; ctx.setLineDash([2, 6]);
    ctx.beginPath(); ctx.moveTo(ap.x, ap.y); ctx.lineTo(p0.x, p0.y); ctx.stroke(); ctx.setLineDash([]);
  }
  updateAimReadout(ghost, v.att);
}

// ═══════════════════════════════════════════════════════════════════════════
//  Main loop
// ═══════════════════════════════════════════════════════════════════════════
let lastT = performance.now(), statsT = 0;
function frame(now) {
  requestAnimationFrame(frame);
  const frameMs = now - lastT;
  const dtReal = Math.min(0.05, frameMs / 1000); lastT = now;
  if (gfx && !document.hidden) adaptQuality(frameMs, now);
  const time = now / 1000;

  cam.tilt += ((settings.tilt ? 1 : 0) - cam.tilt) * Math.min(1, dtReal * 6);
  followCamera(dtReal);

  if (spray) emitSpray(dtReal);
  updateWaves(dtReal);
  if (!paused) {
    let adv = dtReal * SIM_RATE * SPEEDS[speedIdx];
    const nSub = Math.min(64, Math.ceil(adv / MAX_SUB_DT));
    const dt = adv / nSub;
    let dustDt = 0;
    const dustStride = SPEEDS[speedIdx] >= 2 ? 4 : 2;
    for (let i = 0; i < nSub; i++) {
      step(dt);
      dustDt += dt;
      // Dust steps every 2nd substep (every 4th at 2× and faster), never more than 1 time unit at once.
      if ((i + 1) % dustStride === 0 || i === nSub - 1) { stepDust(dustDt); dustDt = 0; }
    }
    for (const b of bodies) if (!b.asteroid && simTime - b.lastTrail >= TRAIL_EVERY) {
      b.lastTrail = simTime; b.trail.push(b.x, b.y);
      if (b.trail.length > TRAIL_LEN * 2) b.trail.splice(0, b.trail.length - TRAIL_LEN * 2);
    }
  }

  refreshHeavy();
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ctx.clearRect(0, 0, W, H);
  if (settings.grid) drawGrid();
  if (settings.trails) drawTrails();
  drawDust();
  drawBodies(time);
  drawEffects(dtReal);
  drawAim(now, time);

  if (gfx) gfx.draw(collectLenses(), collectPanels(), collectWaves());

  if (now - statsT > 250) { statsT = now; updateStats(); }
}

// ═══════════════════════════════════════════════════════════════════════════
//  UI
// ═══════════════════════════════════════════════════════════════════════════
const $ = s => document.querySelector(s);
const hint = $('#hint'), hintMain = $('#hint-main'), hintSub = $('#hint-sub');
const statsEl = $('#stats');
const toastEl = $('#toast');
let toastTimer = 0;
function toast(msg) {
  if (anySheetOpen()) return;
  toastEl.textContent = msg; toastEl.classList.add('show');
  clearTimeout(toastTimer); toastTimer = setTimeout(() => toastEl.classList.remove('show'), 2200);
}
function setHint(main, sub = '') {
  if (!main) { hint.classList.remove('show'); return; }
  if (hintMain.textContent !== main) hintMain.textContent = main;
  if (hintSub.innerHTML !== sub) hintSub.innerHTML = sub;
  hint.classList.add('show');
}
function updateStats() {
  const parts = [`${bodies.length} ${bodies.length === 1 ? 'body' : 'bodies'}`];
  if (dust.length) parts.push(`${dust.length} dust`);
  parts.push(`${SPEEDS[speedIdx]}×`);
  statsEl.innerHTML = parts.join(' · ') + (paused ? ' · <span class="paused">paused</span>' : '');
}

const TUTORIAL = [
  'Press and hold anywhere',
  'Keep holding to grow it, then drag to aim',
  'Follow the dotted path, then let go',
];
let tutorialStep = tutorialDone ? -1 : 0;
function showTutorial() { if (tutorialStep >= 0 && !aim) setHint(TUTORIAL[tutorialStep], tutorialStep === 0 ? 'A quick tap makes an asteroid. Hold longer for planets, stars and black holes.' : ''); }
function advanceTutorial(to) {
  if (tutorialStep < 0 || to <= tutorialStep) return;
  tutorialStep = to;
  if (tutorialStep >= TUTORIAL.length) {
    tutorialStep = -1; tutorialDone = true; persist();
    setTimeout(() => { if (!aim) { setHint('Nice launch', 'Next, try the Orbit tool to drop a moon into a perfect circle'); setTimeout(() => { if (!aim) setHint(null); }, 4200); } }, 300);
  }
}

function updateAimReadout(g, att) {
  const name = KINDS[g.kind].name;
  const main = `${name} · mass ${fmt(g.m)}`;
  if (tutorialStep === 1 && !aim.dragging && tool === 'fling') return setHint(main, 'Drag to aim, release to launch');
  if (tutorialStep === 2) return setHint(TUTORIAL[2], main);
  let sub = '';
  if (tool === 'fling' && !aim.dragging) sub = 'Hold to grow · drag to aim';
  else if (prediction && prediction.impact) {
    const secs = prediction.impact.t / (SIM_RATE * SPEEDS[speedIdx]);
    sub = `<span class="bad">Hits the ${KINDS[prediction.hit.kind].name.toLowerCase()} in ${secs.toFixed(1)}s</span>`;
  } else {
    const o = orbitInfo(g, att);
    if (!o) sub = 'Drifting free';
    else if (!o.bound) sub = `<span class="warn">Escape trajectory</span>`;
    else {
      const secs = o.period / (SIM_RATE * SPEEDS[speedIdx]);
      const shape = o.e < 0.08 ? 'Circular orbit' : o.e < 0.5 ? 'Elliptical orbit' : 'Long elliptical orbit';
      sub = `<span class="good">${shape}</span> · e ${o.e.toFixed(2)} · ${secs < 99 ? secs.toFixed(1) + 's' : '∞'} per lap`;
    }
  }
  setHint(main, sub);
}

// Tools + dock lens
const toolBtns = [...document.querySelectorAll('.tool')];
const lens = $('#dock-lens');
function placeLens(pulse) {
  const btn = toolBtns.find(b => b.dataset.tool === tool);
  lens.style.width = btn.offsetWidth + 'px';
  lens.style.transform = `translateX(${btn.offsetLeft - 6}px)`;
  if (pulse) { lens.classList.remove('pulse'); void lens.offsetWidth; lens.classList.add('pulse'); }
}
function setTool(t, pulse = true) {
  tool = t; persist();
  toolBtns.forEach(b => b.setAttribute('aria-pressed', String(b.dataset.tool === t)));
  placeLens(pulse);
  if (!aim && tutorialStep < 0) {
    const tips = { fling: ['Fling', 'Hold to grow, drag to aim, release to launch'], orbit: ['Orbit', 'Hold to grow, release for a circular orbit. Drag to flip direction.'], dust: ['Dust', 'Paint with your finger. Dust and asteroids start in orbit.'] };
    setHint(...tips[t]); clearTimeout(hintTimer); hintTimer = setTimeout(() => { if (!aim) setHint(null); }, 2600);
  }
}
let hintTimer = 0;
toolBtns.forEach(b => b.addEventListener('click', () => setTool(b.dataset.tool)));

// Play / speed / reset
const playBtn = $('#btn-play');
function setPaused(p) {
  paused = p;
  playBtn.setAttribute('aria-label', p ? 'Play' : 'Pause');
  playBtn.querySelector('.i-pause').classList.toggle('off', p);
  playBtn.querySelector('.i-play').classList.toggle('off', !p);
  updateStats();
}
playBtn.addEventListener('click', () => setPaused(!paused));
const speedBtn = $('#btn-speed');
function setSpeed(i) { speedIdx = clamp(i, 0, SPEEDS.length - 1); speedBtn.textContent = SPEEDS[speedIdx] + '×'; updateStats(); }
speedBtn.addEventListener('click', () => setSpeed((speedIdx + 1) % SPEEDS.length));
$('#btn-reset').addEventListener('click', () => loadScene(scenario, true));

// Sheets
const sheets = { scenes: [$('#sheet-scenes'), $('#btn-scenes')], settings: [$('#sheet-settings'), $('#btn-settings')] };
function toggleSheet(name, force) {
  for (const [k, [sheet, btn]] of Object.entries(sheets)) {
    const open = k === name ? (force ?? !sheet.classList.contains('open')) : false;
    sheet.classList.toggle('open', open); btn.setAttribute('aria-expanded', String(open));
  }
}
sheets.scenes[1].addEventListener('click', () => toggleSheet('scenes'));
sheets.settings[1].addEventListener('click', () => toggleSheet('settings'));
const anySheetOpen = () => Object.values(sheets).some(([s]) => s.classList.contains('open'));

const SCENE_ART = {
  solar: '<circle cx="17" cy="17" r="5" fill="#ffd38a"/><circle cx="17" cy="17" r="11" stroke="currentColor" stroke-opacity=".35" fill="none"/><circle cx="28" cy="17" r="2.3" fill="#60a5d6"/><circle cx="17" cy="17" r="15.5" stroke="currentColor" stroke-opacity=".2" fill="none"/><circle cx="6" cy="27" r="2.6" fill="#daac78"/>',
  binary: '<circle cx="11" cy="17" r="4.5" fill="#ffd38a"/><circle cx="23" cy="17" r="4.5" fill="#ffe8c4"/><ellipse cx="17" cy="17" rx="15" ry="11" stroke="currentColor" stroke-opacity=".3" fill="none"/>',
  figure8: '<path d="M17 17c-4-6-12-6-12 0s8 6 12 0 12-6 12 0-8 6-12 0z" stroke="currentColor" stroke-opacity=".4" fill="none"/><circle cx="5" cy="17" r="3" fill="#ffaa64"/><circle cx="29" cy="17" r="3" fill="#ffe8c4"/><circle cx="17" cy="17" r="3" fill="#b2ccff"/>',
  blackhole: '<ellipse cx="17" cy="17" rx="15" ry="6" fill="none" stroke="#ffb46e" stroke-width="3" stroke-opacity=".7"/><circle cx="17" cy="17" r="5.5" fill="#000" stroke="#ffe2be" stroke-width="1"/>',
  merger: '<circle cx="11" cy="17" r="4" fill="#000" stroke="#ffe2be"/><circle cx="23" cy="17" r="4" fill="#000" stroke="#ffe2be"/><circle cx="17" cy="17" r="10" fill="none" stroke="#c49cff" stroke-opacity=".7"/><circle cx="17" cy="17" r="15" fill="none" stroke="#7cd4ff" stroke-opacity=".45"/>',
  galaxies: '<path d="M9 13c3-4 8-1 6 2s-7 2-6-2zM9 13c-2 5 4 8 7 5" stroke="#ffc48c" fill="none" stroke-width="1.5"/><path d="M25 21c-3 4-8 1-6-2s7-2 6 2zM25 21c2-5-4-8-7-5" stroke="#96c8ff" fill="none" stroke-width="1.5"/>',
  rings: '<circle cx="17" cy="17" r="6.5" fill="#e2cca0"/><ellipse cx="17" cy="17" rx="15" ry="4.5" fill="none" stroke="#ffe2be" stroke-opacity=".7" stroke-width="2"/>',
  empty: '<circle cx="17" cy="17" r="12" fill="none" stroke="currentColor" stroke-opacity=".3" stroke-dasharray="2 3"/>',
};
const sceneList = $('#scene-list');
for (const [id, s] of Object.entries(SCENES)) {
  const b = document.createElement('button');
  b.className = 'scene'; b.dataset.scene = id;
  b.innerHTML = `<svg class="scene-art" viewBox="0 0 34 34">${SCENE_ART[id]}</svg><span><div class="scene-name">${s.name}</div><div class="scene-desc">${s.desc}</div></span>`;
  b.addEventListener('click', () => { loadScene(id, true); toggleSheet(null); });
  sceneList.appendChild(b);
}
const sceneButtons = [...sceneList.children];

const TOGGLES = [
  ['follow', 'Follow the largest body', 'Keep the heaviest object in the middle'],
  ['predict', 'Predicted path', 'Show where a body will go while you aim'],
  ['tilt', 'Tilted view', 'See mass bending the fabric of space'],
  ['lensing', 'Gravitational lensing', 'Heavy objects bend starlight'],
  ['grid', 'Spacetime grid', null],
  ['trails', 'Trails', null],
];
const toggleList = $('#toggle-list');
for (const [key, label, sub] of TOGGLES) {
  const b = document.createElement('button');
  b.className = 'toggle'; b.dataset.key = key; b.setAttribute('role', 'switch'); b.setAttribute('aria-checked', String(settings[key]));
  b.innerHTML = `<span><div class="toggle-label">${label}</div>${sub ? `<div class="toggle-sub">${sub}</div>` : ''}</span><span class="switch"></span>`;
  b.addEventListener('click', () => { settings[key] = !settings[key]; b.setAttribute('aria-checked', String(settings[key])); if (key === 'trails' && !settings.trails) bodies.forEach(x => x.trail = []); persist(); });
  toggleList.appendChild(b);
}
function syncToggle(key) { toggleList.querySelector(`[data-key="${key}"]`)?.setAttribute('aria-checked', String(settings[key])); }

// ═══════════════════════════════════════════════════════════════════════════
//  Input
// ═══════════════════════════════════════════════════════════════════════════
const pointers = new Map();
let pinch = null, pan = null;

function beginAim(sx, sy) {
  const w = unproject(sx, sy);
  aim = { sx0: sx, sy0: sy, sx, sy, wx: w.x, wy: w.y, t0: performance.now(), mass: M_MIN, dragging: false,
          color: { rock: colorFor('rock'), planet: pick(PLANET_COLORS), giant: pick(GIANT_COLORS), star: null, hole: [255,180,110] } };
  Object.defineProperty(aim.color, 'star', { get: () => starColor(aim.mass) });
  advanceTutorial(1);
}
function releaseAim() {
  if (!aim) return;
  const m = aimMass(aim, performance.now());
  const v = aimVelocity(aim);
  const kind = kindOf(m);
  const b = makeBody(aim.wx, aim.wy, v.vx, v.vy, m, aim.color[kind]);
  addBody(b);
  effects.push({ x: b.x, y: b.y, t: 0, life: 0.45, r: b.r * 2 + 10, color: kind === 'hole' ? [255,190,120] : b.color });
  if (bodies.length >= MAX_BODIES) toast('Space is full. Restart or merge some bodies.');
  aim = null; prediction = null;
  if (tutorialStep >= 0) advanceTutorial(3);
  else { clearTimeout(hintTimer); hintTimer = setTimeout(() => { if (!aim) setHint(null); }, 1400); }
}

let sprayAcc = 0, rockAcc = 0;
function emitSpray(dtReal) {
  sprayAcc += dtReal * 520;
  rockAcc += dtReal * 2.6;      // a few asteroids per second, mixed in with the dust
  const w = unproject(spray.sx, spray.sy);
  const att = dominant(w.x, w.y);
  while (sprayAcc >= 1) {
    sprayAcc -= 1;
    const jr = 18 / cam.zoom;
    const x = w.x + (Math.random() - 0.5) * jr, y = w.y + (Math.random() - 0.5) * jr;
    let vx = 0, vy = 0;
    if (att) { const v = circularVelocity(x, y, att, 0, 1); vx = v.vx; vy = v.vy; }
    addDust(x, y, vx * (1 + (Math.random() - 0.5) * 0.02), vy * (1 + (Math.random() - 0.5) * 0.02), 0);
  }
  while (rockAcc >= 1) {
    rockAcc -= 1;
    const jr = 24 / cam.zoom;
    const x = w.x + (Math.random() - 0.5) * jr, y = w.y + (Math.random() - 0.5) * jr;
    let vx = 0, vy = 0;
    if (att) { const v = circularVelocity(x, y, att, 0, 1); vx = v.vx; vy = v.vy; }
    addAsteroid(x, y, vx, vy);
  }
  if (dust.length >= MAX_DUST) setHint('Dust limit reached', `${fmt(MAX_DUST)} grains in orbit. Restart to clear the sky.`);
}

glCanvas.addEventListener('contextmenu', e => e.preventDefault());
glCanvas.addEventListener('pointerdown', e => {
  e.preventDefault();
  if (anySheetOpen()) { toggleSheet(null); return; }
  glCanvas.setPointerCapture?.(e.pointerId);
  pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (e.button === 1 || e.button === 2) { pan = { x: e.clientX, y: e.clientY, id: e.pointerId }; return; }
  if (pointers.size === 2) {
    aim = null; spray = null; prediction = null;
    const [a, b] = [...pointers.values()];
    pinch = { d: Math.hypot(a.x - b.x, a.y - b.y), mx: (a.x + b.x) / 2, my: (a.y + b.y) / 2 };
    setHint(null);
    return;
  }
  if (pointers.size > 2) return;
  if (tool === 'dust') { spray = { sx: e.clientX, sy: e.clientY }; setHint(null); }
  else beginAim(e.clientX, e.clientY);
}, { passive: false });

glCanvas.addEventListener('pointermove', e => {
  if (!pointers.has(e.pointerId)) return;
  pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (pan && pan.id === e.pointerId) {
    setFollow(false);   // panning by hand means the user wants to look elsewhere
    const a = unproject(pan.x, pan.y), b = unproject(e.clientX, e.clientY);
    cam.x += a.x - b.x; cam.y += a.y - b.y; pan.x = e.clientX; pan.y = e.clientY; return;
  }
  if (pinch && pointers.size >= 2) {
    const [a, b] = [...pointers.values()];
    const d = Math.hypot(a.x - b.x, a.y - b.y), mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
    const w0 = unproject(pinch.mx, pinch.my);
    zoomAt(pinch.mx, pinch.my, d / (pinch.d || 1));
    const w1 = unproject(mx, my);
    cam.x += w0.x - w1.x; cam.y += w0.y - w1.y;
    pinch.moved = (pinch.moved || 0) + Math.hypot(mx - pinch.mx, my - pinch.my);
    if (pinch.moved > 60) setFollow(false);   // a two-finger drag is a pan; a plain pinch just zooms
    pinch.d = d; pinch.mx = mx; pinch.my = my;
    return;
  }
  if (spray) { spray.sx = e.clientX; spray.sy = e.clientY; }
  if (aim) {
    aim.sx = e.clientX; aim.sy = e.clientY;
    if (!aim.dragging && Math.hypot(aim.sx - aim.sx0, aim.sy - aim.sy0) > 10) { aim.dragging = true; advanceTutorial(2); }
  }
});
function endPointer(e) {
  if (!pointers.has(e.pointerId)) return;
  pointers.delete(e.pointerId);
  if (pan && pan.id === e.pointerId) { pan = null; return; }
  if (pinch) { if (pointers.size < 2) pinch = null; return; }
  if (spray) { spray = null; setHint(null); }
  if (aim) { if (e.type === 'pointercancel') { aim = null; setHint(null); } else releaseAim(); }
}
glCanvas.addEventListener('pointerup', endPointer);
glCanvas.addEventListener('pointercancel', endPointer);
glCanvas.addEventListener('wheel', e => {
  e.preventDefault();
  zoomAt(e.clientX, e.clientY, Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0015)));
}, { passive: false });

window.addEventListener('keydown', e => {
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  const k = e.key;
  if (k === ' ') { e.preventDefault(); setPaused(!paused); }
  else if (k === '1') setTool('fling');
  else if (k === '2') setTool('orbit');
  else if (k === '3') setTool('dust');
  else if (k === 'r' || k === 'R') loadScene(scenario, true);
  else if (k === ']') setSpeed(speedIdx + 1);
  else if (k === '[') setSpeed(speedIdx - 1);
  else if (k === 't' || k === 'T') { settings.tilt = !settings.tilt; persist(); syncToggle('tilt'); }
  else if (k === 'f' || k === 'F') setFollow(!settings.follow);
  else if (k === 'Escape') { toggleSheet(null); aim = null; spray = null; setHint(null); }
  else if (k === '+' || k === '=') zoomAt(W / 2, H / 2, 1.2);
  else if (k === '-') zoomAt(W / 2, H / 2, 1 / 1.2);
});
document.addEventListener('visibilitychange', () => { lastT = performance.now(); });

// ═══════════════════════════════════════════════════════════════════════════
//  Boot
// ═══════════════════════════════════════════════════════════════════════════
gfx = createGL();
if (!gfx) {
  // 2D fallback: show the scene canvas directly; the empty #gl canvas stays on top for input.
  document.documentElement.classList.add('no-gl');
  glCanvas.parentNode.insertBefore(scene, glCanvas);
  const stars = makeStarTexture(1024).toDataURL('image/png');
  const neb = makeNebulaTexture(512).toDataURL('image/png');
  Object.assign(scene.style, {
    backgroundColor: '#04050a',
    backgroundImage: `url(${stars}), url(${neb})`,
    backgroundSize: '1024px 1024px, 1500px 1500px',
    backgroundBlendMode: 'screen',
  });
}
window.addEventListener('resize', () => { resize(); placeLens(false); });
resize();
setTool(tool, false);
setSpeed(speedIdx);
loadScene(scenario);
showTutorial();
if (document.fonts) document.fonts.ready.then(() => placeLens(false));
if (new URLSearchParams(location.search).has('debug')) window.__g = { get bodies() { return bodies; }, get simTime() { return simTime; }, get quality() { return quality; }, get cam() { return cam; }, get settings() { return settings; }, get dust() { return dust; }, bench() { const t = performance.now(); for (let i = 0; i < 40; i++) { computeAcc(); computeDustAcc(); } return (performance.now() - t) / 40; } };
requestAnimationFrame(t => { lastT = t; frame(t); });

if ('serviceWorker' in navigator && location.protocol !== 'file:') {
  window.addEventListener('load', () => navigator.serviceWorker.register('/sw.js').catch(() => {}));
}
})();
