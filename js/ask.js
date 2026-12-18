/* Ask my portfolio: a tiny retrieval agent that runs in the browser.
   No LLM, no API, no network. BM25 over this page's own [data-kb] passages;
   it only quotes sentences that are on the page and cites where they came from. */
(function () {
  'use strict';
  const d = document;
  const RM = window.matchMedia ? matchMedia('(prefers-reduced-motion: reduce)') : null;
  const reduced = () => !!(RM && RM.matches);
  const K1 = 1.2, B = 0.75, EXP_W = 0.6, MIN_SCORE = 1.2;
  const FALLBACK_EMAIL = 'sutharved2101@gmail.com';

  const STOP = new Set(('a an the and or but of to in on at for with by from as about into than then so if ' +
    'is are was were be been being am do does did doing has have had having can could would should will shall may might must ' +
    'he him his she her they them their you your i me my we our us it its this that these those there here ' +
    'what whats which who whom whose how when why any some much many ever also just very not no yes ' +
    'tell know show give please like get got let ved suthar s t').split(' '));

  // Recruiter vocabulary -> words that actually appear on the page.
  const SYN_RAW = [
    ['cloud', 'aws lambda ec2 s3 terraform docker'],
    ['llm llms', 'rag langgraph agent genai prompt'],
    ['ai', 'ml llm rag agent pytorch tensorflow'],
    ['experience years work job jobs career', 'software engineer 360vrfx fusion aura'],
    ['xr vr ar mr', 'unity openxr quest meta passthrough'],
    ['patent patents invent invention', 'patent invent'],
    ['award awards win won hackathon hackathons', 'winner finalist hackathon'],
    ['education degree college university gpa cgpa study studied', 'pdeu b.tech cgpa'],
    ['contact email hire reach', 'email linkedin'],
    ['java', 'java spring'],
    ['architecture pattern patterns', 'scriptableobject event-driven state machines injection'],
    ['backend', 'api rest fastapi postgresql microservice'],
    ['lead led leadership manage managed team', 'product owner lead team'],
    ['latency performance fast speed', 'ms latency fps'],
    ['sql database databases db', 'sql postgresql sqlite nl-to-sql'],
    ['location where relocate relocation based', 'gandhinagar india relocating'],
    ['shipped ship production prod deployed', 'production deploy release']
  ];

  function stem(w) {
    if (w.length <= 3 || /[^a-z]/.test(w)) return w;
    let s = w;
    if (/ies$/.test(s) && s.length > 4) s = s.slice(0, -3) + 'y';
    else if (/ing$/.test(s) && s.length >= 6) s = s.slice(0, -3);
    else if (/ed$/.test(s) && s.length >= 5) s = s.slice(0, -2);
    else if (/ly$/.test(s) && s.length >= 5) s = s.slice(0, -2);
    else if (/(s|x|z|ch|sh)es$/.test(s) && s.length >= 5) s = s.slice(0, -2);
    else if (/[^sui]s$/.test(s)) s = s.slice(0, -1);
    if (s !== w && /([^aeioulsz])\1$/.test(s)) s = s.slice(0, -1); // shipped -> ship
    if (s.length >= 5 && /e$/.test(s)) s = s.slice(0, -1);           // manage/managed -> manag
    return s;
  }

  function tok(text) {
    const out = [];
    const raw = String(text).toLowerCase().match(/[a-z0-9][a-z0-9.+#-]*[a-z0-9+#]|[a-z0-9]/g) || [];
    for (const t of raw) {
      const parts = /[.-]/.test(t) ? [t].concat(t.split(/[.-]+/)) : [t];
      for (const p of parts) {
        if ((p.length < 2 && !/\d/.test(p)) || STOP.has(p)) continue;
        out.push(stem(p));
      }
    }
    return out;
  }

  const SYN = new Map();
  for (const [keys, vals] of SYN_RAW) {
    const v = tok(vals);
    for (const k of tok(keys)) SYN.set(k, Array.from(new Set((SYN.get(k) || []).concat(v))));
  }

  // ---- index ----
  let chunks = [], passages = [], df = new Map(), avgdl = 1;

  function build() {
    chunks = []; passages = []; df = new Map();
    d.querySelectorAll('[data-kb]').forEach((el, pi) => {
      if (!el.id) el.id = 'kb-' + (pi + 1);
      const title = el.getAttribute('data-kb') || el.id;
      const tags = (el.getAttribute('data-kb-tags') || '').toLowerCase();
      // Read the markup, not the layout, so closed rows and other tracks are indexed too.
      const copy = el.cloneNode(true);
      copy.querySelectorAll('.stack b').forEach(n => n.remove());
      copy.querySelectorAll('h1,h2,h3,p,li,br,div,span.k,span.tagline,span.why,a,button').forEach(n => n.after('\n'));
      const raw = copy.textContent || '';
      const p = { el, id: el.id, title, tags: tags.split(/\s+/), sents: [] };
      const extra = tok(title + ' ' + tags);
      raw.split(/\n+/).forEach(line => {
        line = line.replace(/\s+/g, ' ').trim();
        if (!line) return;
        line.split(/(?<=[.!?])(?<!App\.)\s+(?=[A-Z0-9“"(])/).forEach(s => {
          s = s.trim();
          if (s.length < 3) return;
          const own = tok(s), t = own.concat(extra), tf = new Map();
          t.forEach(w => tf.set(w, (tf.get(w) || 0) + 1));
          // Headings / date lines ("360VRFX — Software Engineer") rank below real sentences.
          const frag = s.split(' ').length < 6 && !/[.!?]$/.test(s);
          const c = { p, i: p.sents.length, text: s, tf, own: new Set(own), len: t.length, w: frag ? 0.35 : 1 };
          p.sents.push(c); chunks.push(c);
          tf.forEach((_, w) => df.set(w, (df.get(w) || 0) + 1));
        });
      });
      passages.push(p);
    });
    avgdl = chunks.reduce((a, c) => a + c.len, 0) / (chunks.length || 1) || 1;
  }

  function search(q) {
    const terms = new Map(), orig = tok(q);
    orig.forEach(w => terms.set(w, 1));
    orig.forEach(w => (SYN.get(w) || []).forEach(x => { if (!terms.has(x)) terms.set(x, EXP_W); }));
    const N = chunks.length, res = [];
    for (const c of chunks) {
      let s = 0, hit = false;
      terms.forEach((wt, w) => {
        const f = c.tf.get(w);
        if (!f) return;
        if (c.own.has(w)) hit = true;
        const n = df.get(w);
        const idf = Math.log(1 + (N - n + 0.5) / (n + 0.5));
        s += wt * idf * f * (K1 + 1) / (f + K1 * (1 - B + B * c.len / avgdl));
      });
      // Matches that come only from the passage title/tags count for less.
      if (s > 0) res.push({ c, s: s * c.w * (hit ? 1 : 0.5) });
    }
    res.sort((a, b) => b.s - a.s);
    return res;
  }

  // Top 2-4 sentences, max 2 per passage, deduped, page order within a passage.
  function pick(res, max) {
    const out = [], per = new Map(), seen = new Set(), top = res.length ? res[0].s : 0;
    for (const r of res) {
      if (out.length >= max) break;
      if (r.s < top * (out.length >= 2 ? 0.45 : 0.3)) break;
      const k = r.c.text.toLowerCase(), n = per.get(r.c.p) || 0;
      if (seen.has(k) || n >= 2) continue;
      seen.add(k); per.set(r.c.p, n + 1); out.push(r.c);
    }
    const order = [];
    out.forEach(c => { if (!order.includes(c.p)) order.push(c.p); });
    return order.flatMap(p => out.filter(c => c.p === p).sort((a, b) => a.i - b.i));
  }

  const lead = p => p.sents.find(c => c.text.length >= 40) || p.sents[0];
  const contactP = () => passages.find(p => p.tags.includes('contact')) ||
    passages.find(p => /contact/i.test(p.title));

  // ---- rendering (text only via textContent / text nodes) ----
  function node(tag, cls, text) {
    const n = d.createElement(tag);
    if (cls) n.className = cls;
    if (text != null) n.textContent = text;
    return n;
  }
  const RX_LINK = /([\w.+-]+@[\w-]+\.[\w.-]*[a-z])|((?:https?:\/\/)?(?:www\.)?(?:linkedin\.com|github\.com)\/[\w\/.-]*[\w\/])/gi;
  function addText(parent, s) {
    let last = 0;
    s.replace(RX_LINK, (m, em, url, off) => {
      parent.append(s.slice(last, off));
      const a = node('a', null, m);
      a.href = em ? 'mailto:' + m : (/^https?:/i.test(m) ? m : 'https://' + m);
      if (!em) { a.target = '_blank'; a.rel = 'noopener'; }
      parent.append(a);
      last = off + m.length;
      return m;
    });
    parent.append(s.slice(last));
  }

  function render(ans, leadText, cs, miss) {
    ans.textContent = '';
    ans.classList.toggle('ask-miss', !!miss);
    const para = node('p', 'ask-text'), srcs = [];
    if (leadText) para.append(node('span', 'ask-lead', leadText), ' ');
    cs.forEach((c, i) => {
      let n = srcs.indexOf(c.p) + 1;
      if (!n) { srcs.push(c.p); n = srcs.length; }
      const q = node('span', 'ask-quote');
      addText(q, '“' + c.text + '”');
      const sup = node('sup', 'cite'), a = node('a', null, '[' + n + ']');
      a.href = '#' + c.p.id;
      a.setAttribute('aria-label', 'Source ' + n + ': ' + c.p.title);
      sup.append(a);
      para.append(q, sup, i < cs.length - 1 ? ' ' : '');
    });
    if (miss && !cs.length) {
      const a = node('a', null, FALLBACK_EMAIL);
      a.href = 'mailto:' + FALLBACK_EMAIL;
      para.append(a);
    }
    ans.append(para);
    if (srcs.length) {
      const ol = node('ol', 'sources');
      srcs.forEach((p, i) => {
        const li = node('li'), a = node('a', null, '[' + (i + 1) + '] ' + p.title);
        a.href = '#' + p.id;
        li.append(a); ol.append(li);
      });
      ans.append(ol);
    }
    return srcs;
  }

  function goTo(id) {
    const t = d.getElementById(id);
    if (!t) return;
    if (!t.getClientRects().length) { const all = d.querySelector('.track [data-track="all"]'); if (all) all.click(); }
    for (let n = t; n; n = n.parentElement) if (n.tagName === 'DETAILS' && !n.open) n.open = true;
    t.scrollIntoView({ behavior: reduced() ? 'auto' : 'smooth', block: 'center' });
    if (!t.hasAttribute('tabindex') && !/^(A|BUTTON|INPUT|TEXTAREA|SELECT)$/.test(t.tagName)) t.setAttribute('tabindex', '-1');
    try { t.focus({ preventScroll: true }); } catch (e) { /* ignore */ }
    t.classList.remove('flash'); void t.offsetWidth; t.classList.add('flash');
    clearTimeout(t._askFlash);
    t._askFlash = setTimeout(() => t.classList.remove('flash'), 1800);
    if (history.replaceState) history.replaceState(null, '', '#' + id);
  }

  // ---- the agent loop ----
  const RX_CONTACT = /\b(contact|e-?mail|reach (him|out|ved)|hire him|get in touch|linkedin|phone)\b/i;
  const RX_SUMMARY = /\b(why (should (i|we) )?hire|summary|summari[sz]e|who is|who's|tl;?dr|overview|in short|pitch)\b/i;
  const RX_EXP = /^\W*(what('?s| is| are)? (his|ved'?s) )?(work )?(experience|background|career|work history|jobs?|roles?)\W*$/i;
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const plural = (n, w) => n + ' ' + w + (n === 1 ? '' : 's');
  let runId = 0;

  async function ask(q, trace, ans) {
    q = (q || '').trim();
    if (!q) return;
    if (!chunks.length) build();
    const my = ++runId;
    trace.textContent = '';
    ans.textContent = '';
    ans.setAttribute('aria-busy', 'true');
    const step = async (w, txt) => {
      if (my !== runId) throw 0;
      const li = node('li');
      li.append(node('b', null, w + ':'), ' ' + txt);
      trace.append(li);
      if (!reduced()) await sleep(120 + Math.random() * 60);
      if (my !== runId) throw 0;
    };
    try {
      await step('plan', '“' + q + '” → search the page');
      const t0 = performance.now();
      const res = search(q);
      let leadText = '', cs = [], miss = false, intent = '';
      const cp = contactP();
      if (RX_CONTACT.test(q) && cp) {
        intent = 'contact';
        cs = cp.sents.slice(0, 4);
      } else if (RX_SUMMARY.test(q)) {
        intent = 'summary';
        leadText = 'In short:';
        let hl = passages.filter(p => p.tags.includes('highlight') && p.sents.length);
        if (hl.length < 3) {
          const extra = [];
          search('unity quest fps vr training lead patent').forEach(r => {
            if (!hl.includes(r.c.p) && !extra.includes(r.c.p) && r.c.p !== cp) extra.push(r.c.p);
          });
          hl = hl.concat(extra);
        }
        cs = hl.slice(0, 3).map(lead);
      } else if (RX_EXP.test(q) && res.length) {
        intent = 'experience';
        const ps = [];
        res.forEach(r => { if (!ps.includes(r.c.p) && r.c.p !== cp) ps.push(r.c.p); });
        cs = ps.slice(0, 3).sort((a, b) => passages.indexOf(a) - passages.indexOf(b)).map(lead);
      } else if (!res.length || res[0].s < MIN_SCORE) {
        miss = true;
        leadText = 'I couldn’t find that on this page. Ved can answer it directly:';
        cs = cp ? cp.sents.slice(0, 3) : [];
      } else {
        cs = pick(res, 4);
      }
      const ms = performance.now() - t0;
      await step('retrieve', 'BM25 over ' + chunks.length + ' chunks → ' + plural(res.length, 'hit') +
        ' (' + ms.toFixed(1) + ' ms)' + (intent ? ' · intent: ' + intent : miss ? ' · below threshold' : ''));
      const titles = [];
      cs.forEach(c => { if (!titles.includes(c.p.title)) titles.push(c.p.title); });
      await step('read', titles.length ? titles.join(', ') : 'nothing relevant');
      const srcs = render(ans, leadText, cs, miss);
      ans.removeAttribute('aria-busy');
      await step('answer', miss ? 'no match; pointed to contact (' + plural(srcs.length, 'source') + ')'
        : 'quoted ' + plural(cs.length, 'sentence') + ', ' + plural(srcs.length, 'source'));
    } catch (e) {
      if (e !== 0) throw e;
    }
  }

  function init() {
    build();
    const form = d.getElementById('askForm'), input = d.getElementById('askInput');
    const trace = d.getElementById('askTrace'), ans = d.getElementById('askAnswer');
    const chips = d.getElementById('askChips');
    if (!form || !input || !trace || !ans) return;
    form.addEventListener('submit', e => { e.preventDefault(); ask(input.value, trace, ans); });
    if (chips) chips.addEventListener('click', e => {
      const b = e.target.closest('[data-q]');
      if (!b) return;
      input.value = b.getAttribute('data-q');
      ask(input.value, trace, ans);
    });
    ans.addEventListener('click', e => {
      const a = e.target.closest('a[href^="#"]');
      if (!a) return;
      e.preventDefault();
      goTo(decodeURIComponent(a.getAttribute('href').slice(1)));
    });
    input.addEventListener('keydown', e => { if (e.key === 'Escape') input.value = ''; });
    d.addEventListener('keydown', e => {
      if (e.key !== '/' || e.ctrlKey || e.metaKey || e.altKey) return;
      const t = e.target;
      if (t && (t.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(t.tagName))) return;
      e.preventDefault();
      input.focus();
    });
  }

  if (d.readyState === 'loading') d.addEventListener('DOMContentLoaded', init);
  else init();
})();
