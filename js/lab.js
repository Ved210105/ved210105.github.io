/*
 * lab.js — "Feel the lag" netcode demo.
 *
 * Two panes: on the left you fly a quadcopter; on the right is what a
 * wingmate sees after the state has crossed a simulated network
 * (20 Hz snapshots, adjustable latency, ±20% jitter, 5% packet loss).
 * Toggle client-side prediction (dead reckoning + smoothed correction)
 * to see the remote drone stop stuttering behind and glide in step.
 *
 * DOM contract: #netlab (canvas), #predict (checkbox), #lag (range),
 * #lagOut (output), #netErr (output). Dependency-free, no modules.
 */
(() => {
  'use strict';

  const canvas = document.getElementById('netlab');
  if (!canvas || !canvas.getContext) return;
  const ctx = canvas.getContext('2d');
  if (!ctx) return;

  const predictEl = document.getElementById('predict');
  const lagEl = document.getElementById('lag');
  const lagOut = document.getElementById('lagOut');
  const errOut = document.getElementById('netErr');

  /* ---------- Constants ---------- */
  const INK = '#0f1a24';
  const MUTED = '#55636f';
  const PANE_BG = '#eef1f2';
  const PANE_BORDER = '#b4bec5';
  const GRID = '#dde2e5';
  const ORANGE = '#fb8022';
  const ROTOR_FILL = '#f8fafb';
  const FONT = '13px Archivo, system-ui, sans-serif';

  const TICK_MS = 50;          // server snapshot rate: 20 Hz
  const JITTER = 0.2;          // ±20% latency jitter
  const LOSS = 0.05;           // 5% packet loss
  const MAX_EXTRAP = 500;      // clamp dead-reckoning horizon (ms)
  const GAP = 12;              // space between panes (CSS px)
  const STACK_BELOW = 560;     // stack panes vertically below this width
  const GRID_STEP = 24;
  const RADIUS = 10;           // pane corner radius
  const TRAIL_N = 28;          // trail points per drone
  const TRAIL_EVERY = 30;      // ms between trail samples
  const POOL = 64;             // in-flight packet slots
  const FIG8_PERIOD = 5500;    // ms per figure-8 loop
  const AUTO_RESUME_MS = 1200; // idle time before autopilot takes over
  const DASH = [4, 3];
  const NO_DASH = [];

  /* ---------- State ---------- */
  let dpr = 1, W = 0, H = 0;
  const paneL = { x: 0, y: 0, w: 1, h: 1 };
  const paneR = { x: 0, y: 0, w: 1, h: 1 };
  const bg = document.createElement('canvas'); // cached static background
  const bgCtx = bg.getContext('2d');

  const reducedMQ = window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)') : null;
  let reduced = !!(reducedMQ && reducedMQ.matches);

  let predict = !!(predictEl && predictEl.checked);
  let lag = lagEl ? Number(lagEl.value) || 0 : 150;

  // Local ("true") drone, positions normalised to 0..1 within a pane.
  let u = 0.5, v = 0.5;          // position
  let vu = 0, vv = 0;            // velocity (normalised units per ms)
  let ang = 0;                   // heading (radians)
  let tu = 0.5, tv = 0.5;        // steering target
  let pu = 0.5, pv = 0.5;        // last pointer position
  let pointerActive = false;
  let interacted = false;
  let autoResumeAt = 0;
  let autoT = 0;

  // Last snapshot received by the remote client.
  let haveRemote = false;
  let rSend = -Infinity, rU = 0.5, rV = 0.5, rVU = 0, rVV = 0, rA = 0;
  // What the remote client actually renders.
  let du = 0.5, dv = 0.5, dA = 0;

  // Packet pool as parallel typed arrays (no per-packet allocation).
  const pActive = new Uint8Array(POOL);
  const pSend = new Float64Array(POOL);
  const pArrive = new Float64Array(POOL);
  const pU = new Float32Array(POOL), pV = new Float32Array(POOL);
  const pVU = new Float32Array(POOL), pVV = new Float32Array(POOL);
  const pA = new Float32Array(POOL);
  let nextTick = 0;

  // Trails: ring buffers of normalised positions.
  const trailL = { xy: new Float32Array(TRAIL_N * 2), head: 0, n: 0 };
  const trailR = { xy: new Float32Array(TRAIL_N * 2), head: 0, n: 0 };
  let nextTrail = 0;

  // Error readout.
  let errAvg = 0;
  let lastErrText = '';
  let nextErrWrite = 0;

  // Loop control.
  let rafId = 0, lastT = 0;
  let simT = 0; // simulation clock (ms)
  let inView = true;

  /* ---------- Helpers ---------- */
  const clamp = (x, a, b) => (x < a ? a : x > b ? b : x);
  const wrapAngle = (a) => {
    while (a > Math.PI) a -= Math.PI * 2;
    while (a < -Math.PI) a += Math.PI * 2;
    return a;
  };

  function roundRectPath(c, x, y, w, h, r) {
    c.beginPath();
    c.moveTo(x + r, y);
    c.lineTo(x + w - r, y);
    c.arcTo(x + w, y, x + w, y + r, r);
    c.lineTo(x + w, y + h - r);
    c.arcTo(x + w, y + h, x + w - r, y + h, r);
    c.lineTo(x + r, y + h);
    c.arcTo(x, y + h, x, y + h - r, r);
    c.lineTo(x, y + r);
    c.arcTo(x, y, x + r, y, r);
    c.closePath();
  }

  /** Drone glyph radius in CSS px, from pane size. */
  function droneR() {
    return clamp(Math.min(paneL.w, paneL.h) * 0.075, 14, 28);
  }

  /* ---------- Layout & static background ---------- */
  function resize() {
    const cw = canvas.clientWidth, ch = canvas.clientHeight;
    if (!cw || !ch) return;
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    W = cw; H = ch;
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
    bg.width = canvas.width;
    bg.height = canvas.height;

    // 1px inset so pane borders are not clipped by the canvas edge.
    const ix = 1, iy = 1, iw = W - 2, ih = H - 2;
    if (W < STACK_BELOW) {
      const ph = (ih - GAP) / 2;
      paneL.x = ix; paneL.y = iy; paneL.w = iw; paneL.h = ph;
      paneR.x = ix; paneR.y = iy + ph + GAP; paneR.w = iw; paneR.h = ph;
    } else {
      const pw = (iw - GAP) / 2;
      paneL.x = ix; paneL.y = iy; paneL.w = pw; paneL.h = ih;
      paneR.x = ix + pw + GAP; paneR.y = iy; paneR.w = pw; paneR.h = ih;
    }
    buildBackground();
    if (!rafId) render(performance.now());
  }

  function drawPaneBg(c, p, label) {
    roundRectPath(c, p.x + 0.5, p.y + 0.5, p.w - 1, p.h - 1, RADIUS);
    c.fillStyle = PANE_BG;
    c.fill();

    // Faint flight-sim floor grid, clipped to the rounded pane.
    c.save();
    c.clip();
    c.beginPath();
    for (let gx = p.x + GRID_STEP; gx < p.x + p.w; gx += GRID_STEP) {
      const sx = Math.round(gx) + 0.5;
      c.moveTo(sx, p.y); c.lineTo(sx, p.y + p.h);
    }
    for (let gy = p.y + GRID_STEP; gy < p.y + p.h; gy += GRID_STEP) {
      const sy = Math.round(gy) + 0.5;
      c.moveTo(p.x, sy); c.lineTo(p.x + p.w, sy);
    }
    c.strokeStyle = GRID;
    c.lineWidth = 1;
    c.stroke();
    // Radar ring at the centre.
    c.beginPath();
    c.arc(p.x + p.w / 2, p.y + p.h / 2, Math.min(p.w, p.h) * 0.32, 0, Math.PI * 2);
    c.stroke();
    c.restore();

    roundRectPath(c, p.x + 0.5, p.y + 0.5, p.w - 1, p.h - 1, RADIUS);
    c.strokeStyle = PANE_BORDER;
    c.stroke();

    c.font = FONT;
    c.fillStyle = MUTED;
    c.textBaseline = 'top';
    c.textAlign = 'left';
    c.fillText(label, p.x + 12, p.y + 11);
  }

  function buildBackground() {
    bgCtx.setTransform(dpr, 0, 0, dpr, 0, 0);
    bgCtx.clearRect(0, 0, W, H);
    drawPaneBg(bgCtx, paneL, 'You, flying');
    drawPaneBg(bgCtx, paneR, 'What your wingmate sees');
  }

  /* ---------- Simulation ---------- */
  function updateLocal(now, dt) {
    const r = droneR();
    const mu = clamp(r * 1.4 / paneL.w, 0, 0.45);
    const mv = clamp(r * 1.4 / paneL.h, 0, 0.45);

    if (pointerActive) {
      tu = pu; tv = pv;
    } else if (!reduced && now >= autoResumeAt) {
      // Autopilot: a lazy figure-8 (1:2 Lissajous curve).
      autoT += dt;
      const w = (autoT / FIG8_PERIOD) * Math.PI * 2;
      tu = 0.5 + 0.32 * Math.sin(w);
      tv = 0.5 + 0.26 * Math.sin(2 * w);
    }
    tu = clamp(tu, mu, 1 - mu);
    tv = clamp(tv, mv, 1 - mv);

    // Ease toward the target, frame-rate independent.
    const pu0 = u, pv0 = v;
    const f = 1 - Math.exp(-dt / 140);
    u += (tu - u) * f;
    v += (tv - v) * f;

    // Smoothed velocity estimate (what the server will broadcast).
    const fv = 1 - Math.exp(-dt / 70);
    vu += ((u - pu0) / dt - vu) * fv;
    vv += ((v - pv0) / dt - vv) * fv;

    // Bank / rotate toward the direction of travel.
    const sx = vu * paneL.w, sy = vv * paneL.h;
    if (sx * sx + sy * sy > 0.0004) {
      ang += wrapAngle(Math.atan2(sy, sx) - ang) * (1 - Math.exp(-dt / 120));
      ang = wrapAngle(ang);
    }
  }

  /** Server: snapshot the local drone at 20 Hz and put it "on the wire". */
  function serverTick(now) {
    if (now - nextTick > 500) nextTick = now; // resumed after a pause
    while (now >= nextTick) {
      nextTick += TICK_MS;
      if (Math.random() < LOSS) continue; // dropped packet
      let slot = -1;
      for (let i = 0; i < POOL; i++) if (!pActive[i]) { slot = i; break; }
      if (slot < 0) continue;
      const delay = lag * (1 + (Math.random() * 2 - 1) * JITTER);
      pActive[slot] = 1;
      pSend[slot] = now;
      pArrive[slot] = now + delay;
      pU[slot] = u; pV[slot] = v;
      pVU[slot] = vu; pVV[slot] = vv;
      pA[slot] = ang;
    }
  }

  /** Client: receive packets whose delivery time has come. */
  function deliver(now) {
    for (let i = 0; i < POOL; i++) {
      if (!pActive[i] || now < pArrive[i]) continue;
      pActive[i] = 0;
      if (pSend[i] <= rSend) continue; // out-of-order: older than what we have
      rSend = pSend[i];
      rU = pU[i]; rV = pV[i]; rVU = pVU[i]; rVV = pVV[i]; rA = pA[i];
      if (!haveRemote) { du = rU; dv = rV; dA = rA; haveRemote = true; }
    }
  }

  function updateRemote(now, dt) {
    if (!haveRemote) return;
    if (predict) {
      // Dead reckoning: last known position + velocity × age of the sample.
      const age = clamp(now - rSend, 0, MAX_EXTRAP);
      const xu = clamp(rU + rVU * age, 0, 1);
      const xv = clamp(rV + rVV * age, 0, 1);
      // Blend toward the prediction (~0.25 per 60 fps frame) so corrections glide.
      const f = 1 - Math.pow(0.75, dt / 16.667);
      du += (xu - du) * f;
      dv += (xv - dv) * f;
      const sx = rVU * paneR.w, sy = rVV * paneR.h;
      const target = sx * sx + sy * sy > 0.0004 ? Math.atan2(sy, sx) : rA;
      dA = wrapAngle(dA + wrapAngle(target - dA) * f);
    } else {
      // No prediction: render exactly the last snapshot received.
      du = rU; dv = rV; dA = rA;
    }
  }

  function pushTrail(t, x, y) {
    t.xy[t.head * 2] = x;
    t.xy[t.head * 2 + 1] = y;
    t.head = (t.head + 1) % TRAIL_N;
    if (t.n < TRAIL_N) t.n++;
  }

  function updateError(now, dt) {
    const e = haveRemote ? Math.hypot((du - u) * paneR.w, (dv - v) * paneR.h) : 0;
    // Exponential moving average ≈ rolling ~1 s window.
    errAvg += (e - errAvg) * (1 - Math.exp(-dt / 500));
    if (now >= nextErrWrite) {
      nextErrWrite = now + 200;
      writeErr();
    }
  }

  function writeErr() {
    if (!errOut) return;
    const txt = Math.round(errAvg) + ' px off';
    if (txt !== lastErrText) { errOut.textContent = txt; lastErrText = txt; }
  }

  /* ---------- Rendering ---------- */
  function drawTrail(t, p) {
    if (t.n < 2) return;
    ctx.lineWidth = 2;
    ctx.lineCap = 'round';
    ctx.strokeStyle = INK;
    const start = (t.head - t.n + TRAIL_N) % TRAIL_N;
    let i0 = start;
    for (let k = 1; k < t.n; k++) {
      const i1 = (start + k) % TRAIL_N;
      ctx.globalAlpha = (k / t.n) * 0.22;
      ctx.beginPath();
      ctx.moveTo(p.x + t.xy[i0 * 2] * p.w, p.y + t.xy[i0 * 2 + 1] * p.h);
      ctx.lineTo(p.x + t.xy[i1 * 2] * p.w, p.y + t.xy[i1 * 2 + 1] * p.h);
      ctx.stroke();
      i0 = i1;
    }
    ctx.globalAlpha = 1;
  }

  /**
   * Top-down quadcopter: X frame, four rotors, body, nose marker.
   * ghost = dashed orange outline only.
   */
  function drawDrone(x, y, a, r, phase, ghost) {
    const k = r * 0.68;      // rotor offset along each axis
    const rr = r * 0.42;     // rotor radius
    ctx.save();
    ctx.translate(x, y);

    if (!ghost) {
      // Soft ground shadow (gives a sense of altitude).
      ctx.globalAlpha = 0.09;
      ctx.fillStyle = INK;
      ctx.beginPath();
      ctx.ellipse(r * 0.25, r * 0.4, r * 1.05, r * 0.95, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.globalAlpha = 1;
    }

    ctx.rotate(a);
    if (ghost) {
      ctx.globalAlpha = 0.45;
      ctx.strokeStyle = ORANGE;
      ctx.setLineDash(DASH);
      ctx.lineWidth = 1.5;
    } else {
      ctx.strokeStyle = INK;
      ctx.lineWidth = Math.max(2, r * 0.13);
    }
    ctx.lineCap = 'round';

    // Arms.
    ctx.beginPath();
    ctx.moveTo(-k, -k); ctx.lineTo(k, k);
    ctx.moveTo(-k, k); ctx.lineTo(k, -k);
    ctx.stroke();

    // Rotors.
    if (!ghost) ctx.lineWidth = 1.5;
    for (let i = 0; i < 4; i++) {
      const cx = i & 1 ? k : -k;
      const cy = i & 2 ? k : -k;
      ctx.beginPath();
      ctx.arc(cx, cy, rr, 0, Math.PI * 2);
      if (!ghost) { ctx.fillStyle = ROTOR_FILL; ctx.fill(); }
      ctx.stroke();
      if (!ghost) {
        // Spinning blade; diagonal pairs counter-rotate like a real quad.
        const b = (i === 0 || i === 3 ? phase : -phase) + i;
        const bx = Math.cos(b) * rr * 0.8, by = Math.sin(b) * rr * 0.8;
        ctx.globalAlpha = 0.4;
        ctx.beginPath();
        ctx.moveTo(cx - bx, cy - by); ctx.lineTo(cx + bx, cy + by);
        ctx.stroke();
        ctx.globalAlpha = 1;
      }
    }

    // Body.
    const s = r * 0.34;
    roundRectPath(ctx, -s, -s, s * 2, s * 2, s * 0.4);
    if (ghost) ctx.stroke();
    else { ctx.fillStyle = INK; ctx.fill(); }

    // Nose marker (direction of travel).
    if (!ghost) {
      ctx.fillStyle = ORANGE;
      ctx.beginPath();
      ctx.moveTo(s + r * 0.32, 0);
      ctx.lineTo(s * 0.35, -s * 0.55);
      ctx.lineTo(s * 0.35, s * 0.55);
      ctx.closePath();
      ctx.fill();
    }

    ctx.setLineDash(NO_DASH);
    ctx.restore();
  }

  function render(now) {
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, W, H);
    if (bg.width) ctx.drawImage(bg, 0, 0, W, H);

    const r = droneR();
    const phase = reduced ? 0.6 : now * 0.02;

    // Left pane: the true drone.
    const lx = paneL.x + u * paneL.w, ly = paneL.y + v * paneL.h;
    drawTrail(trailL, paneL);
    drawDrone(lx, ly, ang, r, phase, false);

    if (reduced && !interacted) {
      ctx.font = FONT;
      ctx.fillStyle = MUTED;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'top';
      ctx.fillText('Move your pointer here', lx, ly + r * 1.6);
      ctx.textAlign = 'left';
    }

    // Right pane status tag.
    ctx.font = FONT;
    ctx.textBaseline = 'top';
    ctx.textAlign = 'right';
    ctx.fillStyle = predict ? ORANGE : MUTED;
    ctx.fillText(predict ? 'Prediction on' : 'Prediction off', paneR.x + paneR.w - 12, paneR.y + 11);
    ctx.textAlign = 'left';

    // Right pane: ghost of the truth, error line, then the remote drone.
    const gx = paneR.x + u * paneR.w, gy = paneR.y + v * paneR.h;
    if (haveRemote) {
      const rx = paneR.x + du * paneR.w, ry = paneR.y + dv * paneR.h;
      drawTrail(trailR, paneR);
      ctx.strokeStyle = ORANGE;
      ctx.lineWidth = 1.5;
      ctx.globalAlpha = 0.85;
      ctx.beginPath();
      ctx.moveTo(gx, gy);
      ctx.lineTo(rx, ry);
      ctx.stroke();
      ctx.globalAlpha = 1;
      drawDrone(gx, gy, ang, r, phase, true);
      drawDrone(rx, ry, dA, r, phase, false);
    } else {
      drawDrone(gx, gy, ang, r, phase, true);
    }
  }

  /* ---------- Main loop ---------- */
  function frame(now) {
    rafId = 0;
    if (!shouldRun()) return;
    const dt = lastT ? clamp(now - lastT, 1, 100) : 16.667;
    lastT = now;
    // All network timing runs on a simulation clock advanced by the clamped
    // frame delta, so a throttled/stalled frame never desyncs the model.
    simT += dt;

    updateLocal(now, dt);
    serverTick(simT);
    deliver(simT);
    updateRemote(simT, dt);
    if (simT >= nextTrail) {
      nextTrail = simT + TRAIL_EVERY;
      pushTrail(trailL, u, v);
      if (haveRemote) pushTrail(trailR, du, dv);
    }
    updateError(simT, dt);
    render(now);

    rafId = requestAnimationFrame(frame);
  }

  function shouldRun() {
    return inView && !document.hidden && W > 0 && (!reduced || interacted);
  }

  function start() {
    if (rafId || !shouldRun()) return;
    lastT = 0;
    nextTick = simT;
    rafId = requestAnimationFrame(frame);
  }

  function stop() {
    if (rafId) cancelAnimationFrame(rafId);
    rafId = 0;
  }

  function sync() {
    if (shouldRun()) start(); else stop();
  }

  /* ---------- Input ---------- */
  function pointerToPane(e) {
    const rect = canvas.getBoundingClientRect();
    const x = e.clientX - rect.left, y = e.clientY - rect.top;
    // Steer from whichever pane the pointer is over (handy on touch).
    const inR = x >= paneR.x && x <= paneR.x + paneR.w && y >= paneR.y && y <= paneR.y + paneR.h;
    const p = inR ? paneR : paneL;
    pu = clamp((x - p.x) / p.w, 0, 1);
    pv = clamp((y - p.y) / p.h, 0, 1);
  }

  function onPointerMove(e) {
    pointerToPane(e);
    pointerActive = true;
    if (!interacted) { interacted = true; sync(); }
  }

  function onPointerEnd(e) {
    // A mouse button release doesn't mean the pointer has left.
    if (e.type === 'pointerup' && e.pointerType === 'mouse') return;
    pointerActive = false;
    autoResumeAt = performance.now() + AUTO_RESUME_MS;
  }

  // Allow vertical page scrolling on touch; horizontal drags and taps steer.
  canvas.style.touchAction = 'pan-y';
  canvas.addEventListener('pointermove', onPointerMove);
  canvas.addEventListener('pointerdown', onPointerMove);
  canvas.addEventListener('pointerleave', onPointerEnd);
  canvas.addEventListener('pointercancel', onPointerEnd);
  canvas.addEventListener('pointerup', onPointerEnd);

  if (predictEl) {
    predictEl.addEventListener('change', () => {
      predict = predictEl.checked;
      if (!rafId) render(performance.now());
    });
  }

  function readLag() {
    if (!lagEl) return;
    lag = Number(lagEl.value) || 0;
    if (lagOut) lagOut.textContent = lag + ' ms';
  }
  if (lagEl) {
    lagEl.addEventListener('input', readLag);
    lagEl.addEventListener('change', readLag);
  }
  readLag();

  /* ---------- Accessibility ---------- */
  canvas.setAttribute('role', 'img');
  if (!canvas.hasAttribute('aria-label')) {
    canvas.setAttribute('aria-label',
      'Interactive netcode demo. Left pane: a drone you steer with your pointer. ' +
      'Right pane: the same drone as a remote player sees it after simulated network latency. ' +
      'Use the prediction toggle and latency slider to compare stutter and position error.');
  }

  /* ---------- Lifecycle ---------- */
  if ('IntersectionObserver' in window) {
    new IntersectionObserver((entries) => {
      inView = entries[entries.length - 1].isIntersecting;
      sync();
    }, { threshold: 0 }).observe(canvas);
  }
  document.addEventListener('visibilitychange', sync);

  if (reducedMQ) {
    const onMQ = () => { reduced = reducedMQ.matches; sync(); if (!rafId) render(performance.now()); };
    if (reducedMQ.addEventListener) reducedMQ.addEventListener('change', onMQ);
    else if (reducedMQ.addListener) reducedMQ.addListener(onMQ);
  }

  if ('ResizeObserver' in window) {
    new ResizeObserver(() => { resize(); sync(); }).observe(canvas);
  } else {
    window.addEventListener('resize', () => { resize(); sync(); });
  }

  // Redraw labels once the webfont is available.
  if (document.fonts && document.fonts.ready) {
    document.fonts.ready.then(() => {
      if (W) { buildBackground(); if (!rafId) render(performance.now()); }
    });
  }

  resize();
  writeErr();
  sync();
})();
