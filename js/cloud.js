/*
 * cloud.js — hero point cloud for the portfolio.
 *
 * Renders the word "VED" as a live, orbitable 3D point cloud and lets the
 * visitor run it through the clean → align → compress pipeline from Ved's
 * patent ("Real-Time Interaction with 3D Point-Cloud Data in XR").
 *
 * DOM contract (all optional except the canvas):
 *   <canvas id="cloud">                         the hero canvas
 *   <div id="pipeline"> <button data-stage="raw|clean|align|compress"> …
 *   <output id="pcount">                        visible point count
 *   <output id="pnote">                         one-sentence stage description
 *
 * Dependency-free, no modules. Canvas 2D, typed arrays, no per-frame allocation.
 */
(function () {
  'use strict';

  var canvas = document.getElementById('cloud');
  if (!canvas || !canvas.getContext) return;
  var ctx = canvas.getContext('2d');
  if (!ctx) return;

  var pipelineEl = document.getElementById('pipeline');
  var pcountEl = document.getElementById('pcount');
  var pnoteEl = document.getElementById('pnote');
  var buttons = pipelineEl ? Array.prototype.slice.call(pipelineEl.querySelectorAll('button[data-stage]')) : [];

  var STAGES = ['raw', 'clean', 'align', 'compress'];
  var RAW = 0, CLEAN = 1, ALIGN = 2, COMPRESS = 3;

  var reduceMotion = !!(window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches);

  /* ------------------------------------------------------------------ */
  /* Tunables                                                            */
  /* ------------------------------------------------------------------ */
  var LAYERS = 5;              // points emitted per sampling cell (random z)
  var DEPTH_FRAC = 0.24;       // extrusion depth as a fraction of font size
  var VOXEL_MUL = 2.2;         // voxel edge = VOXEL_MUL × sampling step
  var OUTLIER_FRAC = 0.15;     // noise points as a fraction of the real scan
  var RAW_ROLL = 18 * Math.PI / 180;
  var RAW_YAW = 25 * Math.PI / 180;
  var BASE_YAW = -0.34;        // resting 3/4 view so depth colours read well
  var BASE_PITCH = 0.2;
  var PITCH_LIMIT = 0.9;
  var HOVER_R = 95;            // CSS px
  var HOVER_PUSH = 26;         // CSS px at the cursor
  var NB = 48;                 // colour buckets (Turbo)
  var AL = 4;                  // alpha levels for fading points
  var STEP_MS = 1100;          // intro auto-advance spacing

  /* ------------------------------------------------------------------ */
  /* Turbo colormap (Google, polynomial approximation), precomputed      */
  /* ------------------------------------------------------------------ */
  var TURBO = new Array(NB);
  (function () {
    // Slightly deepened (×0.88) so the pale greens/yellows stay legible on the light page.
    function c(v) { return Math.max(0, Math.min(255, Math.round(v * 255 * 0.88))); }
    for (var i = 0; i < NB; i++) {
      var t = 0.08 + (i / (NB - 1)) * 0.86;
      var r = 0.13572138 + t * (4.61539260 + t * (-42.66032258 + t * (132.13108234 + t * (-152.94239396 + t * 59.28637943))));
      var g = 0.09140261 + t * (2.19418839 + t * (4.84296658 + t * (-14.18503333 + t * (4.27729857 + t * 2.82956604))));
      var b = 0.10667330 + t * (12.64194608 + t * (-60.58204836 + t * (110.36276771 + t * (-89.90310912 + t * 27.34824973))));
      TURBO[i] = 'rgb(' + c(r) + ',' + c(g) + ',' + c(b) + ')';
    }
  })();

  /* ------------------------------------------------------------------ */
  /* State                                                               */
  /* ------------------------------------------------------------------ */
  var built = false;
  var builtW = 0;              // CSS width the cloud was built for
  var cssW = 0, cssH = 0, dpr = 1;
  var narrow = false;
  var fontSize = 100, wordHalfW = 100;
  var camD = 1000;

  var N = 0, nBase = 0, nOut = 0, nKept = 0;

  // Per-point geometry (world units = CSS px, origin = word centre, y down)
  var cleanX, cleanY, cleanZ;  // clean, upright pose
  var rawX, rawY, rawZ;        // tilted capture (+ outliers' raw positions)
  var voxX, voxY, voxZ;        // voxel centre each point merges into
  var keep;                    // Uint8: 1 if point survives compression

  // Animated state
  var px, py, pz, pa;          // current
  var fx, fy, fz, fa;          // animation start
  var tx, ty, tz, ta;          // animation target
  var delay;                   // per-point stagger in [0,1)
  var scX, scY, scZ;           // scatter offsets

  // Per-frame projection scratch
  var sX, sY, sS, keyArr, order, counts;

  var stage = COMPRESS;        // logical (target) stage
  var anim = { active: false, t0: 0, dur: 1, stag: 0 };
  var scatter = { active: false, t0: 0, dur: 1400 };
  var introQueue = [];         // [{at, stage}]

  // Orbit
  var yaw = 0, pitch = 0, vYaw = 0, vPitch = 0;
  var drag = null;             // active pointer drag
  var hover = { x: 0, y: 0, inside: false, amt: 0 };

  // Clock (only advances while the loop runs, so the intro pauses offscreen)
  var clock = 0, lastTs = 0;
  var running = false, rafId = 0, staticPending = false;
  var inView = true;

  // Depth range for colouring (smoothed)
  var zLo = -100, zHi = 100, zInit = false;

  // Count tween
  var countShown = -1, countFrom = 0, countTo = 0, countT0 = 0;

  /* ------------------------------------------------------------------ */
  /* Helpers                                                             */
  /* ------------------------------------------------------------------ */
  function easeInOut(t) { return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2; }
  function easeOut(t) { return 1 - Math.pow(1 - t, 3); }
  function clamp(v, a, b) { return v < a ? a : v > b ? b : v; }
  function fmt(n) { return n.toLocaleString('en-IN'); }
  function pct(part, whole) { return whole ? Math.round((part / whole) * 100) : 0; }

  /* ------------------------------------------------------------------ */
  /* Canvas sizing                                                       */
  /* ------------------------------------------------------------------ */
  function measure() {
    cssW = canvas.clientWidth || 0;
    cssH = canvas.clientHeight || 0;
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    var w = Math.max(1, Math.round(cssW * dpr));
    var h = Math.max(1, Math.round(cssH * dpr));
    if (canvas.width !== w) canvas.width = w;
    if (canvas.height !== h) canvas.height = h;
  }

  /* ------------------------------------------------------------------ */
  /* Build the point cloud                                               */
  /* ------------------------------------------------------------------ */
  function rasterize(size) {
    var font = '900 ' + Math.round(size) + 'px Archivo, system-ui, sans-serif';
    var off = document.createElement('canvas');
    var octx = off.getContext('2d');
    octx.font = font;
    var tw = octx.measureText('VED').width || size * 2.2;
    var w = Math.ceil(tw + size * 0.4);
    var h = Math.ceil(size * 1.5);
    off.width = w; off.height = h;
    octx.font = font;               // resetting size clears the context state
    octx.textAlign = 'center';
    octx.textBaseline = 'middle';
    octx.fillStyle = '#000';
    octx.fillText('VED', w / 2, h / 2);
    var data = octx.getImageData(0, 0, w, h).data;
    var area = 0, minX = w, minY = h, maxX = -1, maxY = -1;
    for (var y = 0; y < h; y++) {
      for (var x = 0; x < w; x++) {
        if (data[(y * w + x) * 4 + 3] > 127) {
          area++;
          if (x < minX) minX = x; if (x > maxX) maxX = x;
          if (y < minY) minY = y; if (y > maxY) maxY = y;
        }
      }
    }
    return { data: data, w: w, h: h, area: area, minX: minX, minY: minY, maxX: maxX, maxY: maxY };
  }

  function build() {
    measure();
    if (cssW < 20 || cssH < 20) return false;
    narrow = cssW < 700;
    fontSize = narrow ? cssW * 0.36 : Math.min(cssW * 0.24, cssH * 0.42);
    fontSize = Math.max(60, fontSize);

    var r = rasterize(fontSize);
    if (r.area < 50) return false;

    var targetWord = narrow ? 6000 : 11000;
    var step = Math.sqrt((r.area * LAYERS) / targetWord);
    var depth = fontSize * DEPTH_FRAC;
    var bx = (r.minX + r.maxX + 1) / 2, by = (r.minY + r.maxY + 1) / 2;
    wordHalfW = (r.maxX - r.minX + 1) / 2;
    var wordHalfH = (r.maxY - r.minY + 1) / 2;
    camD = Math.max(wordHalfW * 3.2, 900);

    // --- Word: jittered samples inside the glyphs, random continuous z ---
    var X = [], Y = [], Z = [];
    for (var gy = r.minY; gy <= r.maxY; gy += step) {
      for (var gx = r.minX; gx <= r.maxX; gx += step) {
        for (var k = 0; k < LAYERS; k++) {
          var sx = gx + Math.random() * step, sy = gy + Math.random() * step;
          var ix = sx | 0, iy = sy | 0;
          if (ix >= r.w || iy >= r.h) continue;
          if (r.data[(iy * r.w + ix) * 4 + 3] > 127) {
            X.push(sx - bx); Y.push(sy - by); Z.push((Math.random() - 0.5) * depth);
          }
        }
      }
    }

    // --- Ground scan: concentric LiDAR-style elliptical rings under the word ---
    var nGround = narrow ? 500 : 900;
    var rings = 9, groundY = wordHalfH + fontSize * 0.2;
    var ringW = 0;
    for (var ri = 1; ri <= rings; ri++) ringW += ri;
    for (ri = 1; ri <= rings; ri++) {
      var f = ri / rings;
      var cnt = Math.round(nGround * ri / ringW);
      var ax = wordHalfW * (narrow ? 0.95 : 1.25) * f, az = wordHalfW * (narrow ? 0.42 : 0.5) * f;
      var phase = Math.random() * Math.PI * 2;
      for (var j = 0; j < cnt; j++) {
        var ang = phase + (j / cnt) * Math.PI * 2 + (Math.random() - 0.5) * 0.02;
        var rj = 1 + (Math.random() - 0.5) * 0.025;
        X.push(Math.cos(ang) * ax * rj);
        Y.push(groundY + (Math.random() - 0.5) * 2);
        Z.push(Math.sin(ang) * az * rj);
      }
    }

    nBase = X.length;
    nOut = Math.round(nBase * OUTLIER_FRAC);
    N = nBase + nOut;
    allocate(N);

    // Raw capture transform: roll about z, yaw about y, then an offset
    var cr = Math.cos(RAW_ROLL), sr = Math.sin(RAW_ROLL);
    var cyw = Math.cos(RAW_YAW), syw = Math.sin(RAW_YAW);
    var offX = fontSize * 0.16, offY = -fontSize * 0.1, offZ = fontSize * 0.1;

    var minX = Infinity, minY = Infinity, minZ = Infinity;
    for (var i = 0; i < nBase; i++) {
      var x = X[i], y = Y[i], z = Z[i];
      cleanX[i] = x; cleanY[i] = y; cleanZ[i] = z;
      var x1 = x * cr - y * sr, y1 = x * sr + y * cr;
      rawX[i] = x1 * cyw + z * syw + offX;
      rawY[i] = y1 + offY;
      rawZ[i] = -x1 * syw + z * cyw + offZ;
      if (x < minX) minX = x; if (y < minY) minY = y; if (z < minZ) minZ = z;
    }

    // --- Outliers: stray returns in a big volume around the raw scan ---
    for (i = nBase; i < N; i++) {
      var ox = (Math.random() * 2 - 1) * wordHalfW * 1.45 + offX;
      var oy = (Math.random() * 2 - 1) * fontSize * 0.95 + offY;
      var oz = (Math.random() * 2 - 1) * fontSize * 1.1 + offZ;
      rawX[i] = ox; rawY[i] = oy; rawZ[i] = oz;
      // "clean" target for an outlier: drift outward while fading
      var len = Math.sqrt(ox * ox + oy * oy + oz * oz) || 1;
      var push = fontSize * (0.5 + Math.random() * 0.6);
      cleanX[i] = ox + (ox / len) * push;
      cleanY[i] = oy + (oy / len) * push;
      cleanZ[i] = oz + (oz / len) * push;
      voxX[i] = cleanX[i]; voxY[i] = cleanY[i]; voxZ[i] = cleanZ[i];
      keep[i] = 0;
    }

    // --- Voxel-grid downsample (on the clean, aligned pose) ---
    var v = step * VOXEL_MUL;
    var grid = new Map();
    var K = 4096;
    nKept = 0;
    for (i = 0; i < nBase; i++) {
      var vx = Math.floor((cleanX[i] - minX) / v);
      var vy = Math.floor((cleanY[i] - minY) / v);
      var vz = Math.floor((cleanZ[i] - minZ) / v);
      var key = vx + vy * K + vz * K * K;
      voxX[i] = minX + (vx + 0.5) * v;
      voxY[i] = minY + (vy + 0.5) * v;
      voxZ[i] = minZ + (vz + 0.5) * v;
      if (grid.has(key)) { keep[i] = 0; }
      else { grid.set(key, i); keep[i] = 1; nKept++; }
    }

    for (i = 0; i < N; i++) delay[i] = Math.random();
    builtW = cssW;
    built = true;
    zInit = false;
    return true;
  }

  function allocate(n) {
    cleanX = new Float32Array(n); cleanY = new Float32Array(n); cleanZ = new Float32Array(n);
    rawX = new Float32Array(n); rawY = new Float32Array(n); rawZ = new Float32Array(n);
    voxX = new Float32Array(n); voxY = new Float32Array(n); voxZ = new Float32Array(n);
    keep = new Uint8Array(n);
    px = new Float32Array(n); py = new Float32Array(n); pz = new Float32Array(n); pa = new Float32Array(n);
    fx = new Float32Array(n); fy = new Float32Array(n); fz = new Float32Array(n); fa = new Float32Array(n);
    tx = new Float32Array(n); ty = new Float32Array(n); tz = new Float32Array(n); ta = new Float32Array(n);
    delay = new Float32Array(n);
    scX = new Float32Array(n); scY = new Float32Array(n); scZ = new Float32Array(n);
    sX = new Float32Array(n); sY = new Float32Array(n); sS = new Float32Array(n);
    keyArr = new Int16Array(n); order = new Uint32Array(n);
    counts = new Uint32Array(NB * AL + 1);
  }

  /* ------------------------------------------------------------------ */
  /* Stages                                                              */
  /* ------------------------------------------------------------------ */
  // Write the target pose for stage s into tx/ty/tz/ta (stages are cumulative).
  function setTargets(s) {
    for (var i = 0; i < nBase; i++) {
      if (s >= COMPRESS) {
        tx[i] = voxX[i]; ty[i] = voxY[i]; tz[i] = voxZ[i]; ta[i] = keep[i] ? 1 : 0;
      } else if (s >= ALIGN) {
        tx[i] = cleanX[i]; ty[i] = cleanY[i]; tz[i] = cleanZ[i]; ta[i] = 1;
      } else {
        tx[i] = rawX[i]; ty[i] = rawY[i]; tz[i] = rawZ[i]; ta[i] = 1;
      }
    }
    for (i = nBase; i < N; i++) {
      if (s === RAW) { tx[i] = rawX[i]; ty[i] = rawY[i]; tz[i] = rawZ[i]; ta[i] = 1; }
      else { tx[i] = cleanX[i]; ty[i] = cleanY[i]; tz[i] = cleanZ[i]; ta[i] = 0; }
    }
  }

  function snapToTargets() {
    px.set(tx); py.set(ty); pz.set(tz); pa.set(ta);
    anim.active = false;
  }

  function startAnim(dur, stag) {
    fx.set(px); fy.set(py); fz.set(pz); fa.set(pa);
    anim.active = true; anim.t0 = clock; anim.dur = dur; anim.stag = stag;
  }

  function stageCount(s) {
    if (s === RAW) return N;
    if (s === COMPRESS) return nKept;
    return nBase;
  }

  function stageNote(s) {
    switch (s) {
      case RAW:
        return 'Raw scan: ' + fmt(N) + ' points, including ' + fmt(nOut) + ' stray noise points and a tilted capture.';
      case CLEAN:
        return 'Removed ' + fmt(nOut) + ' noise points (−' + pct(nOut, N) + '%).';
      case ALIGN:
        return 'Undid a 25° yaw and 18° roll and re-centred the scan so every frame lines up.';
      default:
        return 'Merged near-duplicate points into a voxel grid: ' + fmt(nBase) + ' → ' + fmt(nKept) +
          ' (−' + pct(nBase - nKept, nBase) + '%), shape intact.';
    }
  }

  function updateUI(s, instant) {
    for (var i = 0; i < buttons.length; i++) {
      buttons[i].setAttribute('aria-pressed', buttons[i].getAttribute('data-stage') === STAGES[s] ? 'true' : 'false');
    }
    if (pnoteEl) pnoteEl.textContent = stageNote(s);
    var target = stageCount(s);
    if (instant || countShown < 0) {
      countFrom = countTo = target; countShown = -1; writeCount(target);
    } else {
      countFrom = countShown; countTo = target; countT0 = clock;
    }
  }

  function writeCount(n) {
    if (n === countShown) return;
    countShown = n;
    if (pcountEl) pcountEl.textContent = fmt(n) + ' points';
  }

  function tickCount() {
    if (countShown === countTo) return;
    var u = clamp((clock - countT0) / 750, 0, 1);
    writeCount(Math.round(countFrom + (countTo - countFrom) * easeOut(u)));
  }

  // Go to a stage. Animated unless reduced motion (or `instant`).
  function goTo(s, instant) {
    stage = s;
    if (!built) { updateUIIfBuilt(); return; }
    setTargets(s);
    if (reduceMotion || instant) {
      snapToTargets();
      updateUI(s, true);
      requestStatic();
    } else {
      startAnim(1000, 0.3);
      updateUI(s, false);
      ensureRunning();
    }
  }

  function updateUIIfBuilt() {
    for (var i = 0; i < buttons.length; i++) {
      buttons[i].setAttribute('aria-pressed', buttons[i].getAttribute('data-stage') === STAGES[stage] ? 'true' : 'false');
    }
  }

  /* ------------------------------------------------------------------ */
  /* Intro                                                               */
  /* ------------------------------------------------------------------ */
  function playIntro() {
    stage = RAW;
    setTargets(RAW);
    // Start from a big random sphere, invisible, then fly in.
    var R = Math.max(cssW, cssH) * 0.9;
    for (var i = 0; i < N; i++) {
      var u = Math.random() * 2 - 1, th = Math.random() * Math.PI * 2;
      var rr = R * (0.5 + Math.random() * 0.5), s = Math.sqrt(1 - u * u);
      px[i] = Math.cos(th) * s * rr; py[i] = u * rr; pz[i] = Math.sin(th) * s * rr; pa[i] = 0;
    }
    startAnim(1900, 0.45);
    updateUI(RAW, true);
    var t = clock + 1900 + STEP_MS;
    introQueue = [
      { at: t, stage: CLEAN },
      { at: t + STEP_MS, stage: ALIGN },
      { at: t + STEP_MS * 2, stage: COMPRESS }
    ];
  }

  /* ------------------------------------------------------------------ */
  /* Scatter (click / Enter)                                             */
  /* ------------------------------------------------------------------ */
  function doScatter() {
    if (!built || reduceMotion) return;
    var base = fontSize * 0.9;
    for (var i = 0; i < N; i++) {
      var u = Math.random() * 2 - 1, th = Math.random() * Math.PI * 2, s = Math.sqrt(1 - u * u);
      var m = base * (0.25 + Math.random() * 0.75);
      scX[i] = Math.cos(th) * s * m; scY[i] = u * m; scZ[i] = Math.sin(th) * s * m;
    }
    scatter.active = true; scatter.t0 = clock;
    ensureRunning();
  }

  function scatterK() {
    if (!scatter.active) return 0;
    var t = (clock - scatter.t0) / scatter.dur;
    if (t >= 1) { scatter.active = false; return 0; }
    return t < 0.2 ? easeOut(t / 0.2) : 1 - easeInOut((t - 0.2) / 0.8);
  }

  /* ------------------------------------------------------------------ */
  /* Simulation step                                                     */
  /* ------------------------------------------------------------------ */
  function update(dt) {
    // Intro queue
    while (introQueue.length && clock >= introQueue[0].at) goTo(introQueue.shift().stage);

    // Stage animation
    if (anim.active) {
      var T = (clock - anim.t0) / anim.dur;
      if (T >= 1) {
        snapToTargets();
      } else {
        var stag = anim.stag, span = 1 - stag;
        for (var i = 0; i < N; i++) {
          var u = (T - delay[i] * stag) / span;
          if (u <= 0) { px[i] = fx[i]; py[i] = fy[i]; pz[i] = fz[i]; pa[i] = fa[i]; continue; }
          if (u > 1) u = 1;
          var e = easeInOut(u);
          px[i] = fx[i] + (tx[i] - fx[i]) * e;
          py[i] = fy[i] + (ty[i] - fy[i]) * e;
          pz[i] = fz[i] + (tz[i] - fz[i]) * e;
          // Fade quickly so removed points read as "gone", not dimmed
          var ea = ta[i] < fa[i] ? Math.min(1, u * 1.6) : e;
          pa[i] = fa[i] + (ta[i] - fa[i]) * ea;
        }
      }
    }

    // Orbit inertia
    var f = dt / 16.667;
    if (!drag) {
      yaw += vYaw * f;
      pitch += vPitch * f;
      var damp = Math.pow(0.94, f);
      vYaw *= damp; vPitch *= damp;
      if (Math.abs(vYaw) < 1e-5) vYaw = 0;
      if (Math.abs(vPitch) < 1e-5) vPitch = 0;
    }
    pitch = clamp(pitch, -PITCH_LIMIT - BASE_PITCH, PITCH_LIMIT - BASE_PITCH);

    // Hover strength eases in/out
    var hTarget = hover.inside && !drag ? 1 : 0;
    hover.amt += (hTarget - hover.amt) * Math.min(1, 0.12 * f);

    tickCount();
  }

  /* ------------------------------------------------------------------ */
  /* Render                                                              */
  /* ------------------------------------------------------------------ */
  function render(dt) {
    var W = canvas.width, H = canvas.height;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.globalAlpha = 1;
    ctx.clearRect(0, 0, W, H);
    if (!built) return;

    var swayYaw = reduceMotion ? 0 : Math.sin(clock * 0.00035) * 0.16;
    var swayPitch = reduceMotion ? 0 : Math.sin(clock * 0.00023) * 0.05;
    var ay = BASE_YAW + yaw + swayYaw;
    var ap = clamp(BASE_PITCH + pitch + swayPitch, -PITCH_LIMIT, PITCH_LIMIT);
    var cY = Math.cos(ay), sYw = Math.sin(ay), cP = Math.cos(ap), sP = Math.sin(ap);

    var cx = (cssW / 2) * dpr;
    var cy = cssH * (narrow ? 0.36 : 0.40) * dpr;
    var D = camD;
    var k = scatterK();
    var hx = hover.x * dpr, hy = hover.y * dpr;
    var hr = HOVER_R * dpr, hr2 = hr * hr;
    var hpush = HOVER_PUSH * dpr * hover.amt;
    var doHover = hpush > 0.05;

    var curMin = Infinity, curMax = -Infinity;
    var lo = zLo, range = Math.max(1, zHi - zLo);
    var KEYS = NB * AL;
    counts.fill(0);

    for (var i = 0; i < N; i++) {
      var a = pa[i];
      if (a < 0.05) { keyArr[i] = -1; continue; }
      var x = px[i], y = py[i], z = pz[i];
      if (k) { x += scX[i] * k; y += scY[i] * k; z += scZ[i] * k; }
      // yaw about y, then pitch about x
      var x1 = x * cY + z * sYw;
      var z1 = -x * sYw + z * cY;
      var y2 = y * cP - z1 * sP;
      var z2 = y * sP + z1 * cP;
      if (i < nBase) { if (z2 < curMin) curMin = z2; if (z2 > curMax) curMax = z2; }
      var p = D / (D + z2);
      if (p <= 0) { keyArr[i] = -1; continue; }
      var X = cx + x1 * p * dpr, Y = cy + y2 * p * dpr;
      if (doHover) {
        var dx = X - hx, dy = Y - hy, d2 = dx * dx + dy * dy;
        if (d2 < hr2 && d2 > 0.01) {
          var d = Math.sqrt(d2), q = 1 - d / hr;
          var push = q * q * hpush / d;
          X += dx * push; Y += dy * push;
        }
      }
      // depth → 0 (far) .. 1 (near)
      var tn = 1 - (z2 - lo) / range;
      tn = tn < 0 ? 0 : tn > 1 ? 1 : tn;
      var b = (tn * (NB - 1) + 0.5) | 0;
      var al = a >= 0.97 ? AL - 1 : Math.round(a * AL) - 1;
      if (al < 0) al = 0;
      var key = b * AL + al;
      keyArr[i] = key;
      counts[key + 1]++;
      sX[i] = X; sY[i] = Y;
      sS[i] = clamp((1.1 + 1.5 * tn) * p, 1.1, 2.6) * dpr;
    }

    // Smooth depth range toward this frame's range (for stable colours)
    if (curMax > curMin) {
      if (!zInit || reduceMotion) { zLo = curMin; zHi = curMax; zInit = true; }
      else {
        var zs = 1 - Math.pow(0.9, (dt || 16.667) / 16.667);   // frame-rate independent
        zLo += (curMin - zLo) * zs; zHi += (curMax - zHi) * zs;
      }
    }

    // Counting sort by (colour bucket, alpha level): far buckets drawn first
    for (var c = 1; c <= KEYS; c++) counts[c] += counts[c - 1];
    for (i = 0; i < N; i++) {
      var kk = keyArr[i];
      if (kk >= 0) order[counts[kk]++] = i;
    }
    // counts[kk] now holds the end index of key kk; start = counts[kk-1] (or 0)
    var start = 0;
    for (var key2 = 0; key2 < KEYS; key2++) {
      var end = counts[key2];
      if (end > start) {
        var bucket = (key2 / AL) | 0, alv = key2 % AL;
        ctx.fillStyle = TURBO[bucket];
        ctx.globalAlpha = (alv + 1) / AL;
        ctx.beginPath();
        for (var j = start; j < end; j++) {
          var idx = order[j], s = sS[idx], h = s * 0.5;
          ctx.rect(sX[idx] - h, sY[idx] - h, s, s);
        }
        ctx.fill();
      }
      start = end;
    }
    ctx.globalAlpha = 1;
  }

  /* ------------------------------------------------------------------ */
  /* Loop control                                                        */
  /* ------------------------------------------------------------------ */
  function frame(ts) {
    rafId = 0;
    if (!running) return;
    var dt = lastTs ? Math.min(ts - lastTs, 50) : 16.667;
    lastTs = ts;
    clock += dt;
    update(dt);
    render(dt);
    rafId = requestAnimationFrame(frame);
  }

  function shouldRun() { return built && !reduceMotion && inView && !document.hidden; }

  function ensureRunning() {
    if (shouldRun()) {
      if (!running) { running = true; lastTs = 0; if (!rafId) rafId = requestAnimationFrame(frame); }
    } else if (running) {
      running = false;
      if (rafId) { cancelAnimationFrame(rafId); rafId = 0; }
    }
  }

  // Reduced motion: render a single frame on demand.
  function requestStatic() {
    if (!reduceMotion) return;
    if (staticPending) return;
    staticPending = true;
    requestAnimationFrame(function () {
      staticPending = false;
      tickCount();
      render();   // first pass measures the depth range…
      render();   // …second pass colours with it (static mode has no smoothing frames)
    });
  }

  /* ------------------------------------------------------------------ */
  /* Input                                                               */
  /* ------------------------------------------------------------------ */
  function localXY(e) {
    var r = canvas.getBoundingClientRect();
    return { x: e.clientX - r.left, y: e.clientY - r.top };
  }

  canvas.addEventListener('pointerdown', function (e) {
    if (e.pointerType === 'mouse' && e.button !== 0) return;
    var p = localXY(e);
    drag = { id: e.pointerId, type: e.pointerType, sx: p.x, sy: p.y, lx: p.x, ly: p.y, moved: 0, lastMove: performance.now() };
    vYaw = 0; vPitch = 0;
    try { canvas.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
  });

  canvas.addEventListener('pointermove', function (e) {
    var p = localXY(e);
    if (e.pointerType === 'mouse') { hover.x = p.x; hover.y = p.y; hover.inside = true; }
    if (!drag || drag.id !== e.pointerId) return;
    var dx = p.x - drag.lx, dy = p.y - drag.ly;
    drag.lx = p.x; drag.ly = p.y;
    drag.moved = Math.max(drag.moved, Math.hypot(p.x - drag.sx, p.y - drag.sy));
    if (drag.moved < 5) return;
    var dYaw = dx * 0.0065;
    // On touch only horizontal drags orbit; vertical scroll belongs to the page.
    var dPitch = drag.type === 'touch' ? 0 : -dy * 0.005;
    yaw += dYaw; pitch += dPitch;
    pitch = clamp(pitch, -PITCH_LIMIT - BASE_PITCH, PITCH_LIMIT - BASE_PITCH);
    vYaw = vYaw * 0.4 + dYaw * 0.6;
    vPitch = vPitch * 0.4 + dPitch * 0.6;
    drag.lastMove = performance.now();
    if (reduceMotion) requestStatic();
  });

  function endDrag(e, cancelled) {
    if (!drag || drag.id !== e.pointerId) return;
    var wasClick = !cancelled && drag.moved < 5;
    if (performance.now() - drag.lastMove > 90 || reduceMotion) { vYaw = 0; vPitch = 0; }
    drag = null;
    try { canvas.releasePointerCapture(e.pointerId); } catch (err) { /* ignore */ }
    if (wasClick) doScatter();
  }
  canvas.addEventListener('pointerup', function (e) { endDrag(e, false); });
  canvas.addEventListener('pointercancel', function (e) { endDrag(e, true); });
  canvas.addEventListener('pointerleave', function (e) { if (e.pointerType === 'mouse') hover.inside = false; });

  canvas.addEventListener('keydown', function (e) {
    var handled = true;
    var step = reduceMotion ? 0.15 : 0.035;
    switch (e.key) {
      case 'ArrowLeft': if (reduceMotion) yaw -= step; else vYaw -= step; break;
      case 'ArrowRight': if (reduceMotion) yaw += step; else vYaw += step; break;
      case 'Enter': case ' ': case 'Spacebar': doScatter(); break;
      default: handled = false;
    }
    if (handled) {
      e.preventDefault();
      if (reduceMotion) requestStatic(); else ensureRunning();
    }
  });

  buttons.forEach(function (btn) {
    btn.addEventListener('click', function () {
      var s = STAGES.indexOf(btn.getAttribute('data-stage'));
      if (s < 0) return;
      introQueue = [];              // user takes over from the intro
      userPicked = true;
      goTo(s);
    });
  });

  /* ------------------------------------------------------------------ */
  /* Visibility, resize                                                  */
  /* ------------------------------------------------------------------ */
  if ('IntersectionObserver' in window) {
    new IntersectionObserver(function (entries) {
      inView = entries[entries.length - 1].isIntersecting;
      ensureRunning();
    }, { threshold: 0 }).observe(canvas);
  }
  document.addEventListener('visibilitychange', ensureRunning);

  var resizeTimer = 0;
  function onResize() {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(function () {
      if (!fontsDone) return;
      var w = canvas.clientWidth;
      if (!built || Math.abs(w - builtW) > 1) {
        // Width changed: rebuild cloud at the new scale, keep the current stage.
        var wasBuilt = built;
        if (build()) {
          introQueue = [];
          scatter.active = false;
          if (!wasBuilt && !reduceMotion) { playIntro(); ensureRunning(); }
          else goTo(stage, true);
        }
      } else {
        measure();             // height-only change (e.g. mobile URL bar)
      }
      if (reduceMotion) requestStatic();
      ensureRunning();
    }, 180);
  }
  window.addEventListener('resize', onResize);
  if ('ResizeObserver' in window) new ResizeObserver(onResize).observe(canvas);

  /* ------------------------------------------------------------------ */
  /* Boot                                                                */
  /* ------------------------------------------------------------------ */
  canvas.tabIndex = 0;
  canvas.setAttribute('role', 'img');
  canvas.setAttribute('aria-label',
    'Interactive 3D point cloud of the letters VED. Drag or use the arrow keys to orbit; click or press Enter to scatter the points. ' +
    'The pipeline buttons run the scan through clean, align and compress stages.');
  canvas.style.touchAction = 'pan-y';

  var fontsDone = false;
  var userPicked = false;
  function waitForFonts() {
    var timeout = new Promise(function (res) { setTimeout(res, 3000); });
    if (!document.fonts || !document.fonts.ready) return timeout;
    var load = document.fonts.load ? document.fonts.load('900 100px Archivo').catch(function () {}) : Promise.resolve();
    return Promise.race([Promise.all([load, document.fonts.ready]).catch(function () {}), timeout]);
  }

  function start() {
    fontsDone = true;
    if (!build()) return;   // zero-size canvas: the resize observer will retry
    if (reduceMotion || userPicked) {
      // Reduced motion, or the visitor already chose a stage before fonts loaded.
      goTo(userPicked ? stage : COMPRESS, true);
    } else {
      playIntro();
      ensureRunning();
    }
  }

  // Until the cloud is ready, a click on a stage only records it; set UI to compress.
  stage = COMPRESS;
  updateUIIfBuilt();
  waitForFonts().then(start, start);
})();
