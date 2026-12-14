# Gravity

A pocket universe in the browser. Fling planets, drop moons into orbit, paint dust rings and
watch black holes bend the starlight behind them. Installable as an app and works offline.

**Live:** https://gravity-sim-khaki.vercel.app

## How to play

| Tool | What it does |
|---|---|
| **Fling** | Press and hold to grow a body (asteroid → planet → gas giant → star → black hole), drag to aim, release to launch. A dotted line shows where it will go, with a readout of the orbit it will end up in. |
| **Orbit** | Hold and release to drop a body into a circular orbit around whatever pulls on it hardest. Drag to flip the direction. |
| **Dust** | Paint with your finger. Every grain starts in orbit, so you can draw rings. |

Pinch or scroll to zoom; two fingers or right-drag to pan.
The camera follows the heaviest body (or the shared centre of near-equal twins); panning turns that off.
Keys: `Space` pause, `1` `2` `3` tools, `[` `]` speed, `T` tilt, `F` follow, `R` restart, `Esc` cancel.

## How it works

- **Physics:** N-body gravity with a symplectic (velocity-Verlet) integrator and fixed substeps,
  so orbits keep their energy instead of spiralling. Dust is massless, feels only heavy bodies and steps at half rate,
  so up to 12,000 grains can orbit at once. Collisions merge bodies, conserving momentum, and hard hits throw debris.
- **Rendering:** the scene is drawn to an offscreen 2D canvas and composited in one WebGL pass
  with a procedural starfield. Heavy bodies bend that starfield (thin-lens deflection).
- **Liquid glass:** the UI panels are painted by the same shader, using each element's
  `getBoundingClientRect()`. The rim refraction and the prismatic chrome edge are ported from the
  [liquid-glass skill](https://github.com/jmagjohn/liquid-glass-skill)
  (`effects/edge-refraction`, MIT). The DOM keeps the text, so everything stays accessible.
- **Performance:** pixel ratio capped at 2 and stepped down automatically when frames run long.

## Develop

```bash
npm install
npm run dev       # http://localhost:5173  (add ?debug to expose window.__g)
npm run build     # always build before shipping; output in dist/
npm run preview
```

Vercel builds with `npm run build` and serves `dist/` (see `vercel.json`).

## Licences

Geist and Geist Mono fonts: SIL Open Font License (`licenses/geist-OFL.txt`).
Refraction and edge-light shader maths adapted from sudarshanmg/liquid-glass, MIT (`licenses/edge-refraction.LICENSE`).
