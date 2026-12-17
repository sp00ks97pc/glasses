// ==UserScript==
// @name         Souk Glasses Bridge
// @namespace    sp00kysales
// @version      2.16
// @description  Sends Souk cards from chosen folders to Meta Ray-Ban Display glasses. Scroll with the Neural Band or a Bluetooth media button; buy only with the button (two presses to confirm).
// @match        https://souk.to/*
// @match        https://*.souk.to/*
// @grant        GM_xmlhttpRequest
// @grant        GM_setValue
// @grant        GM_getValue
// @grant        GM_setClipboard
// @grant        unsafeWindow
// @connect      firebaseio.com
// @connect      firebasedatabase.app
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  // ---------- constants ----------
  const BUY_SEL = 'button[data-slot="autobuy-primary"]';
  const SCROLLER_SEL = '[data-virtuoso-scroller], [data-test-id="virtuoso-scroller"], [data-testid="virtuoso-scroller"]';
  const DB = 'https://souk-glasses-default-rtdb.europe-west1.firebasedatabase.app'; // Firebase Realtime Database URL
  const TAB_ID = Math.random().toString(36).slice(2, 10);
  const CONFIRM_MS = 1500;     // second press must come within this
  const MIN_CONFIRM_GAP = 90;  // and not faster than this (stops one press counting twice)
  const MAX_CARDS = 50;
  const HOLD_MS = 800;      // after jumping to a new card, hold it this long before jumping again
  const BOOT = Math.random().toString(36).slice(2, 8);
  const ACTIONS = ['buy', 'next', 'prev', 'photoNext', 'photoPrev', 'cancel', 'arm'];
  const ACTION_LABEL = { buy: 'Buy (press twice)', next: 'Older card', prev: 'Newer card', photoNext: 'Next photo', photoPrev: 'Previous photo', cancel: 'Cancel', arm: 'Arm / view-only' };

  // ---------- config ----------
  function rand(n) {
    const a = 'abcdefghijkmnpqrstuvwxyz23456789';
    const r = crypto.getRandomValues(new Uint8Array(n));
    let s = '';
    for (const x of r) s += a[x % a.length];
    return s;
  }
  const DEFAULTS = {
    enabled: true,
    armed: false,
    folders: 'Jellycat Manual',
    allFolders: false,
    maxAgeMin: 15,
    pageUrl: '',
    topic: '',
    collapsed: false,
    keymap: {
      'MediaPlayPause': 'buy', 'ms:play': 'buy', 'ms:pause': 'buy',
      'MediaTrackNext': 'next', 'ms:nexttrack': 'next',
      'MediaTrackPrevious': 'prev', 'ms:previoustrack': 'prev',
      // volume keys usually get grabbed by Windows - the helper turns them into F13 / F14 while Chrome is in front
      'AudioVolumeUp': 'photoPrev', 'F13': 'photoPrev',
      'AudioVolumeDown': 'photoNext', 'F14': 'photoNext'
    }
  };
  let cfg;
  try { cfg = Object.assign({}, DEFAULTS, JSON.parse(GM_getValue('sgb_cfg', '{}'))); }
  catch (e) { cfg = Object.assign({}, DEFAULTS); }
  if (!cfg.topic) cfg.topic = 'souk-' + rand(22);
  if (cfg.keymapVer !== 2) {
    // v2: + / - on the remote change photos (they used to be arm / cancel)
    cfg.keymap = Object.assign({}, cfg.keymap, {
      'AudioVolumeUp': 'photoPrev', 'F13': 'photoPrev', 'AudioVolumeDown': 'photoNext', 'F14': 'photoNext'
    });
    cfg.keymapVer = 2;
  }
  cfg.armed = false; // always start in view-only after a reload
  const away = true;   // single mode: double pinch on the glasses always buys
  function save() { GM_setValue('sgb_cfg', JSON.stringify(cfg)); }
  save();

  // ---------- state ----------
  const cards = [];          // index 0 = newest
  const seen = new Set();
  let idx = 0;
  let pending = null;        // { id, until, at }
  let status = null;         // { kind, text, exp }
  let statusTimer = null;
  let seq = 0;
  let firstScanDone = false;
  const startedAt = Date.now();
  let colMap = [], colMapAt = 0;
  let lastPubErr = '', lastPubOk = 0, pubCount = 0;
  let cmdLink = false;
  let mediaState = 'off', mediaErr = '';
  let learning = null;
  let lastInput = '';
  let lastAct = '', lastActAt = 0;
  let lastJumpAt = 0, jumpDue = 0;
  function scheduleJump() { jumpDue = Math.max(Date.now() + 200, lastJumpAt + HOLD_MS); }
  function checkJump() {
    if (!jumpDue || Date.now() < jumpDue) return;
    jumpDue = 0;
    if (pending) return;                         // never move away from a card mid-confirm
    if (idx !== 0) { idx = 0; status = null; lastJumpAt = Date.now(); publish(); renderPanel(); }
  }

  const norm = s => (s || '').replace(/\s+/g, ' ').trim().toLowerCase();
  const watchedNames = () => cfg.folders.split(',').map(norm).filter(Boolean);

  // ---------- feed reading ----------
  function buildColMap() {
    colMap = [];
    const names = watchedNames();
    if (!names.length) return;
    for (const el of document.querySelectorAll('body *')) {
      if (el.childElementCount > 1) continue;
      if (el.closest('#sgb-panel')) continue;
      const t = norm(el.textContent);
      if (!t || t.length > 40 || !names.includes(t)) continue;
      let a = el.parentElement, col = null;
      for (let i = 0; a && i < 12; i++, a = a.parentElement) {
        const n = a.querySelectorAll(SCROLLER_SEL).length;
        if (n === 1) { col = a; break; }
        if (n > 1) break;
      }
      if (col && !colMap.some(c => c.el === col)) colMap.push({ el: col, name: el.textContent.trim() });
    }
  }

  function cardRoot(btn) {
    const art = btn.closest('article');
    if (art && art.querySelector('a[href*="/items/"]') && art.querySelectorAll(BUY_SEL).length === 1) return art;
    let a = btn;
    for (let i = 0; a && i < 10; i++) {
      a = a.parentElement;
      if (!a) return null;
      if (a.querySelector('a[href*="/items/"]')) {
        return a.querySelectorAll(BUY_SEL).length === 1 ? a : null;
      }
    }
    return null;
  }

  function itemId(card) {
    const l = card.querySelector('a[href*="/items/"]');
    const m = l && l.href.match(/\/items\/(\d+)/);
    return m ? m[1] : null;
  }

  function extract(card, id, folder) {
    const link = card.querySelector('a[href*="/items/"]');
    // all listing photos, main first, de-duplicated by Vinted photo id
    const imgs = [];
    const seenPhoto = new Set();
    for (const im of card.querySelectorAll('img')) {
      const src = im.currentSrc || im.src;
      if (!src || src.startsWith('data:')) continue;
      const key = (src.match(/\/t\/([^/]+)\//) || [])[1] || src;
      const small = /\/310x430\//.test(src);
      if (seenPhoto.has(key)) {
        // prefer Souk's smaller copy of the same photo - loads much faster on the glasses
        if (small) { const i = imgs.findIndex(u => u.includes('/t/' + key + '/')); if (i >= 0) imgs[i] = src; }
        continue;
      }
      seenPhoto.add(key);
      imgs.push(src); // keep exact URL: Vinted's ?s= signature is tied to the size
    }
    imgs.splice(6);
    const img = imgs[0] || '';
    const lines = (card.innerText || '').split('\n').map(s => s.trim()).filter(Boolean);
    const priceIdx = lines.findIndex(l => /£\s?\d/.test(l));
    const priceLine = priceIdx >= 0 ? lines[priceIdx] : '';
    const pm = priceLine.match(/£\s?\d[\d,]*(?:\.\d{1,2})?/);
    const condRe = /new with tags|new without tags|very good|\bgood\b|satisfactory/i;
    const condIdx = lines.findIndex(l => condRe.test(l) && l.length < 40);
    const condLine = condIdx >= 0 ? lines[condIdx] : '';
    // seller rating: Souk shows e.g. "4.7" then "(104)"
    let rating = '', reviews = '';
    const rIdx = lines.findIndex(l => /^[0-5](\.\d)?$/.test(l));
    if (rIdx >= 0) { rating = lines[rIdx]; const m = (lines[rIdx + 1] || '').match(/^\((\d[\d,]*)\)$/); if (m) reviews = m[1]; }
    // Souk's green "repost" arrows icon: aria-label "Repost · Occurrence #2"
    const rpEl = card.querySelector('[aria-label^="Repost"]');
    const repost = rpEl ? (((rpEl.getAttribute('aria-label') || '').match(/#\s*(\d+)/) || [])[1] || '1') : '';
    const ageIdx = lines.findIndex(l => /^\d+\s?(s|m|h|d)\s+ago$/i.test(l));
    const ageLine = ageIdx >= 0 ? lines[ageIdx] : '';
    // Souk condition flags (e.g. "Stain", "Hole") sit between the review count and the age
    const flags = [];
    if (ageIdx > 0) {
      let from = -1;
      if (rIdx >= 0 && rIdx < ageIdx) from = rIdx + (reviews ? 2 : 1);
      else { for (let i = ageIdx - 1; i >= 0 && i >= ageIdx - 4; i--) if (/^[\u{1F1E6}-\u{1F1FF}]{2}$/u.test(lines[i])) { from = i + 1; break; } }
      if (from < 0) from = ageIdx;
      for (let i = Math.max(0, from); i < ageIdx; i++) {
        const l = lines[i].replace(/^[^A-Za-z]+/, '').trim();
        if (l && l.length <= 20 && /^[A-Za-z][A-Za-z \-]*$/.test(l)) flags.push(l);
      }
    }
    let desc = '';
    if (condIdx >= 0 && lines[condIdx + 1] && !/£\s?\d/.test(lines[condIdx + 1])) desc = lines[condIdx + 1];
    const junk = /^(buy|buy now|see|research|autobuy|bought|offer|make offer|\d+\s?(s|m|h|d|sec|min)s?\b.*|.*\bago)$/i;
    const cands = lines.filter(l => !junk.test(l) && !/£\s?\d/.test(l) && l !== condLine && l.length >= 3 && l.length <= 160);
    cands.sort((a, b) => b.length - a.length);
    return {
      id,
      title: ((priceIdx > 0 ? lines[priceIdx - 1] : '') || cands[0] || '').slice(0, 110),
      price: pm ? pm[0].replace(/\s/g, '') : '',
      cond: condLine.slice(0, 30),
      desc: desc.slice(0, 200),
      rating,
      reviews,
      flags,
      repost,
      soukAge: ageLine.replace(/\s+ago$/i, ''),
      img,
      imgs,
      folder,
      ts: Date.now(),
      url: link ? link.href : '',
      old: !firstScanDone
    };
  }

  function scan() {
    if (!cfg.enabled) return;
    if (Date.now() - colMapAt > 3000) { buildColMap(); colMapAt = Date.now(); }
    const btns = document.querySelectorAll(BUY_SEL);
    const batch = [];
    for (const b of btns) {
      const card = cardRoot(b);
      if (!card) continue;
      const id = itemId(card);
      if (!id || seen.has(id)) continue;
      const col = colMap.find(c => c.el.contains(card));
      if (!col && !cfg.allFolders) continue;
      const data = extract(card, id, col ? col.name : '');
      if (!data.title && !data.img) continue; // not rendered yet, try next tick
      seen.add(id);
      batch.push(data);
    }
    if (batch.length) {
      if (!firstScanDone) {
        for (const d of batch) cards.push(d);        // keep feed order, newest at top
      } else {
        for (const d of batch.reverse()) cards.unshift(d);
        const now = Date.now();
        if (pending || now - lastJumpAt < HOLD_MS) {
          // keep showing the same card; jump to the newest once things settle
          idx = Math.min(idx + batch.length, cards.length - 1);
          if (!pending) scheduleJump();
        } else {
          idx = 0; lastJumpAt = now;
        }
      }
      while (cards.length > MAX_CARDS) cards.pop();
      if (idx > cards.length - 1) idx = Math.max(0, cards.length - 1);
      publish();
    }
    if (!firstScanDone && (btns.length || Date.now() - startedAt > 8000)) firstScanDone = true;
  }

  function findBuyBtn(id) {
    for (const b of document.querySelectorAll(BUY_SEL)) {
      const card = cardRoot(b);
      if (card && itemId(card) === id) return b;
    }
    return null;
  }

  // ---------- status ----------
  function currentStatus() {
    const now = Date.now();
    const c = cards[idx];
    if (pending && c && pending.id === c.id && now < pending.until) {
      return { kind: 'confirm', text: 'Press again to buy ' + (c.price || ''), until: pending.until };
    }
    if (status && now < status.exp) return { kind: status.kind, text: status.text };
    if (away) return { kind: 'away', text: 'AWAY · double pinch buys' };
    return { kind: 'idle', text: cfg.armed ? 'Armed' : 'View-only' };
  }

  let refreshDue = 0; // when a status message or confirm prompt runs out, resend so the glasses clear it
  function setStatus(kind, text, ms) {
    status = { kind, text, exp: Date.now() + (ms || 3000) };
    refreshDue = status.exp + 60;
    publish();
  }
  function checkRefresh() {
    if (refreshDue && Date.now() >= refreshDue) { refreshDue = 0; publish(); }
  }

  // ---------- actions ----------
  function act(a, source) {
    if (!cfg.enabled) return;
    const now = Date.now();
    if (a === lastAct && now - lastActAt < MIN_CONFIRM_GAP && source !== 'glasses') return; // one press seen twice
    lastAct = a; lastActAt = now;

    if (a === 'next' || a === 'prev') {
      if (!cards.length) return;
      pending = null; status = null; jumpDue = 0;
      idx = Math.max(0, Math.min(cards.length - 1, idx + (a === 'next' ? 1 : -1)));
      lastJumpAt = Date.now() + 2200; // you're browsing: don't auto-jump for ~3s
      publish(); renderPanel();
      return;
    }
    if (a === 'photoNext' || a === 'photoPrev') { photoStep(a === 'photoNext' ? 1 : -1); return; }
    if (a === 'cancel') {
      if (pending) { pending = null; setStatus('info', 'Cancelled', 1500); }
      return;
    }
    if (a === 'arm') {
      cfg.armed = !cfg.armed; save(); pending = null;
      setStatus('info', cfg.armed ? 'Armed - button can buy' : 'View-only', 2000);
      renderPanel();
      return;
    }
    if (a === 'buy') {
      const c = cards[idx];
      if (!c) { setStatus('info', 'No card', 1500); return; }
      if (c.bought) { setStatus('info', 'Already bought', 2000); return; }
      if (now - c.ts > cfg.maxAgeMin * 60000) { setStatus('bad', 'Too old to buy from glasses', 2500); return; }
      if (pending && pending.id === c.id && now < pending.until) {
        pending = null;
        doBuy(c);
        return;
      }
      pending = { id: c.id, until: now + CONFIRM_MS, at: now };
      refreshDue = pending.until + 60;
      publish();
    }
  }

  function glassesBuy(id) {
    if (!away) { setStatus('info', 'Away mode is off', 2000); return; }
    const c = cards.find(x => x.id === id);
    if (!c) { setStatus('bad', 'Card no longer listed', 2500); return; }
    if (c.bought) { setStatus('info', 'Already bought', 2000); return; }
    if (Date.now() - c.ts > cfg.maxAgeMin * 60000) { setStatus('bad', 'Too old to buy from glasses', 2500); return; }
    pending = null;
    doBuy(c);
  }

  function snap(b) { return (b.innerText || '') + '|' + b.className + '|' + b.disabled; }

  function doBuy(c) {
    if (c.test) { setStatus('ok', 'Test card - nothing bought', 3000); return; }
    const btn = findBuyBtn(c.id);
    if (!btn) { setStatus('bad', 'Not on PC screen - buy on Souk', 4000); return; }
    if (btn.disabled || btn.getAttribute('aria-disabled') === 'true') { setStatus('bad', 'Buy button not ready', 3000); return; }
    const before = snap(btn);
    setStatus('busy', 'Buying ' + (c.price || '') + '...', 6000);
    try { btn.click(); } catch (e) { console.error('[SGB] click failed', e); }
    const t0 = Date.now();
    const iv = setInterval(() => {
      const b2 = findBuyBtn(c.id);
      if (!b2) {
        clearInterval(iv); c.bought = true;
        console.log('[SGB] card gone after click (likely bought)', c.id);
        setStatus('ok', 'Sent - card gone, likely bought', 4000);
      } else if (b2.disabled || b2.getAttribute('aria-disabled') === 'true' || snap(b2) !== before) {
        clearInterval(iv); c.bought = true;
        console.log('[SGB] LANDED', c.id);
        setStatus('ok', 'Buy registered ' + (c.price || ''), 4000);
      } else if (Date.now() - t0 > 4000) {
        clearInterval(iv);
        console.warn('[SGB] NOT LANDED', c.id);
        setStatus('bad', "Didn't register - check Souk", 5000);
      }
    }, 200);
  }

  // ---------- 3D Secure: after a buy, Souk turns the button into "3D Secure" - click it once
  // so the bank approval window opens. Approving the payment is still done by you in your bank app.
  // Souk shows it as an amber button with a padlock + price, labelled "Click here to complete the purchase"
  const SECURE_RE = /3\s*d\s*-?\s*secure|\b3ds\b|complete the purchase/i;
  function secureState(b, card) {
    const t = (b.textContent || '') + ' ' + (b.getAttribute('aria-label') || '') + ' ' + (b.getAttribute('title') || '');
    if (SECURE_RE.test(t) || b.querySelector('svg[data-icon="lock"], svg.fa-lock')) return true;
    // the "complete the purchase" hint / "Autobuy 3DS" row can sit next to the button rather than inside it
    const ct = card.textContent || '';
    return /complete the purchase|Autobuy 3DS/i.test(ct) && !/\bBought\b|\bSuccess\b/.test(b.textContent || '');
  }
  const btnText = new Map();      // card id -> last seen button text
  const secureClicked = new Set();
  function check3ds() {
    if (!isLeader) return;
    for (const b of document.querySelectorAll(BUY_SEL)) {
      const card = cardRoot(b); if (!card) continue;
      const id = itemId(card); if (!id) continue;
      const sec = secureState(b, card);
      const prev = btnText.get(id);
      btnText.set(id, sec);
      // only act when a button changes INTO 3D Secure while we're running (never on old cards at load)
      if (prev === false && sec && !secureClicked.has(id)) {
        secureClicked.add(id);
        console.log('[SGB] 3D Secure button - clicking', id);
        try { b.click(); } catch (e) { console.error('[SGB] 3DS click failed', e); }
        setStatus('busy', '3D Secure opened - approve in your bank app', 15000);
      }
    }
  }

  // ---------- input: keys + media session ----------
  const lastChanAt = {};
  function onInput(code) {
    lastInput = code;
    if (learning) {
      for (const k of Object.keys(cfg.keymap)) if (k === code) delete cfg.keymap[k];
      cfg.keymap[code] = learning;
      learning = null; save(); renderPanel();
      return;
    }
    const a = cfg.keymap[code];
    if (!a) { renderPanel(); return; }
    // One press can reach the page twice: as a key ("MediaPlayPause") and as a media-session
    // event ("ms:play"). Count it once - a real double press arrives twice on the same channel.
    const chan = code.startsWith('ms:') ? 'ms' : 'key', other = chan === 'ms' ? 'key' : 'ms', t = Date.now();
    lastChanAt[chan + ':' + a] = t;
    if (t - (lastChanAt[other + ':' + a] || 0) < 400) { renderPanel(); return; }
    act(a, 'button');
    renderPanel();
  }

  // Remote + / -: next / previous photo of the card on the glasses
  let photoCmd = null, photoSeq = 0;
  function photoStep(dir) {
    if (!cards.length) return;
    photoCmd = { dir, seq: ++photoSeq, ts: Date.now() };
    lastJumpAt = Date.now() + 5000; // looking through photos: hold this card
    publish();
  }

  window.addEventListener('keydown', e => {
    const t = e.target;
    const typing = t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.isContentEditable);
    if (learning) {
      if (e.key === 'Escape') { learning = null; renderPanel(); return; }
      e.preventDefault(); e.stopPropagation();
      onInput(e.key);
      return;
    }
    if (typing && !/^(Media|Audio)/.test(e.key)) return;
    if (cfg.keymap[e.key]) { e.preventDefault(); e.stopPropagation(); onInput(e.key); }
  }, true);

  let audioEl = null;
  function wavBlob() {
    const sr = 8000, n = sr * 6;
    const buf = new ArrayBuffer(44 + n * 2), v = new DataView(buf);
    let p = 0;
    const w = s => { for (const ch of s) v.setUint8(p++, ch.charCodeAt(0)); };
    const u32 = x => { v.setUint32(p, x, true); p += 4; };
    const u16 = x => { v.setUint16(p, x, true); p += 2; };
    w('RIFF'); u32(36 + n * 2); w('WAVE'); w('fmt '); u32(16); u16(1); u16(1); u32(sr); u32(sr * 2); u16(2); u16(16);
    w('data'); u32(n * 2);
    for (let i = 0; i < n; i++) { v.setInt16(p, (Math.random() * 4 - 2) | 0, true); p += 2; }
    return new Blob([buf], { type: 'audio/wav' });
  }
  function blobToDataUrl(b) {
    return new Promise(res => { const r = new FileReader(); r.onload = () => res(r.result); r.readAsDataURL(b); });
  }
  async function enableMediaKeys() {
    mediaErr = '';
    const blob = wavBlob();
    const srcs = [URL.createObjectURL(blob), await blobToDataUrl(blob)];
    for (const src of srcs) {
      try {
        audioEl = new Audio(src);
        audioEl.loop = true;
        audioEl.volume = 0.02;
        await audioEl.play();
        setupMediaSession();
        mediaState = 'on';
        renderPanel();
        return;
      } catch (e) { mediaErr = String((e && e.message) || e); }
    }
    mediaState = 'error';
    renderPanel();
  }
  function setupMediaSession() {
    if (!('mediaSession' in navigator)) { mediaErr = 'No Media Session support'; return; }
    const ms = navigator.mediaSession;
    try { ms.metadata = new MediaMetadata({ title: 'Souk Glasses Bridge', artist: 'Media keys active' }); } catch (e) {}
    for (const a of ['play', 'pause', 'nexttrack', 'previoustrack', 'stop']) {
      try {
        ms.setActionHandler(a, () => {
          onInput('ms:' + a);
          if (audioEl && audioEl.paused) audioEl.play().catch(() => {});
        });
      } catch (e) {}
    }
    try { ms.playbackState = 'playing'; } catch (e) {}
  }

  // ---------- link to glasses (Firebase) ----------
  // ---------- only one Souk tab talks to the glasses ----------
  let isLeader = false;
  function leaderTick() {
    let cur = null;
    try { cur = JSON.parse(GM_getValue('sgb_leader', 'null')); } catch (e) {}
    const now = Date.now();
    if (!cur || cur.id === TAB_ID || now - cur.t > 6000) {
      GM_setValue('sgb_leader', JSON.stringify({ id: TAB_ID, t: now }));
      if (!isLeader) { isLeader = true; publish(); renderPanel(); }
    } else if (isLeader) { isLeader = false; renderPanel(); }
  }
  window.addEventListener('beforeunload', () => {
    try { const cur = JSON.parse(GM_getValue('sgb_leader', 'null')); if (cur && cur.id === TAB_ID) GM_setValue('sgb_leader', 'null'); } catch (e) {}
  });

  let pubQueued = false;
  function publish() {
    if (pubQueued) return;
    pubQueued = true;
    queueMicrotask(() => { pubQueued = false; doPublish(); });
  }
  function doPublish() {
    if (!cfg.enabled || !isLeader) return;
    const c = cards[idx] || null;
    const payload = {
      v: 1, boot: BOOT, seq: ++seq, sent: Date.now(),
      armed: cfg.armed, away, idx, total: cards.length,
      card: c && { id: c.id, title: c.title, price: c.price, cond: c.cond, desc: c.desc || '', rating: c.rating || '', reviews: c.reviews || '', flags: c.flags || [], repost: c.repost || '', soukAge: c.soukAge || '', img: c.img, imgs: c.imgs || [], folder: c.folder, ts: c.ts, isNew: !c.old },
      photoCmd: photoCmd || undefined,
      status: currentStatus()
    };
    GM_xmlhttpRequest({
      method: 'PUT',
      url: DB + '/g/' + cfg.topic + '/state.json',
      data: JSON.stringify(payload),
      headers: { 'Content-Type': 'application/json' },
      onload: r => {
        if (r.status >= 400) lastPubErr = 'Firebase error ' + r.status + ' - glasses not updating';
        else { lastPubErr = ''; lastPubOk = Date.now(); pubCount++; }
        renderPanel();
      },
      onerror: () => { lastPubErr = 'network error sending to glasses'; renderPanel(); }
    });
  }

  let cmdConn = 0, lastCmdTs = Date.now();
  const lastCmdTsByType = {};
  function processCmd(m) {
    if (!m || m.v !== 1 || !m.ts || !m.type) return;
    const k = m.type;
    if (m.ts <= (lastCmdTsByType[k] || lastCmdTs)) return;
    lastCmdTsByType[k] = m.ts;
    if (!isLeader) return;
    const age = Math.abs(Date.now() - m.ts);
    if (m.type === 'nav' && age < 15000) act(m.dir > 0 ? 'next' : 'prev', 'glasses');
    else if (m.type === 'away' && age < 15000) {
      pending = null; // only one mode now - double pinch always buys
      renderPanel();
    } else if (m.type === 'hold' && age < 8000) {
      // first pinch on the glasses: keep the current card on screen for a few seconds
      lastJumpAt = Math.max(lastJumpAt, Date.now() + Math.min(m.ms || 3000, 6000) - HOLD_MS);
      if (jumpDue) scheduleJump();
    } else if (m.type === 'buy' && age < 8000 && m.id) glassesBuy(String(m.id));
  }
  function listenCmds() {
    const my = ++cmdConn;
    let retried = false;
    const retry = () => {
      if (retried || my !== cmdConn) return;
      retried = true; cmdLink = false; renderPanel();
      setTimeout(listenCmds, 5000);
    };
    let buf = '', evName = '';
    const handleData = (ev, data) => {
      if (ev === 'cancel' || ev === 'auth_revoked') { retry(); return; }
      if (ev !== 'put' && ev !== 'patch') return;
      cmdLink = true; renderPanel();
      let o; try { o = JSON.parse(data); } catch (e) { return; }
      if (!o || !o.data) return;
      // each command type has its own slot (cmd/nav, cmd/buy …) so they can't overwrite each other
      if (o.path === '/') {
        if (o.data.v) processCmd(o.data);
        else Object.values(o.data).filter(x => x && x.ts).sort((a, b) => a.ts - b.ts).forEach(processCmd);
      } else processCmd(o.data);
    };
    try {
      GM_xmlhttpRequest({
        method: 'GET',
        url: DB + '/g/' + cfg.topic + '/cmd.json',
        headers: { 'Accept': 'text/event-stream' },
        responseType: 'stream',
        onloadstart: async r => {
          try {
            const reader = r.response.getReader();
            const dec = new TextDecoder();
            for (;;) {
              const { value, done } = await reader.read();
              if (done) break;
              buf += dec.decode(value, { stream: true });
              let i;
              while ((i = buf.indexOf('\n')) >= 0) {
                const line = buf.slice(0, i).replace(/\r$/, ''); buf = buf.slice(i + 1);
                if (line.startsWith('event:')) evName = line.slice(6).trim();
                else if (line.startsWith('data:')) handleData(evName, line.slice(5).trim());
              }
            }
          } catch (e) { console.warn('[SGB] glasses link dropped', e); }
          retry();
        },
        onerror: retry,
        ontimeout: retry
      });
    } catch (e) { retry(); }
  }

  // ---------- panel ----------
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, ch => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch]));
  function glassesLink() {
    if (!cfg.pageUrl) return '';
    const base = cfg.pageUrl.trim().replace(/[?#].*$/, '');
    return base + '?t=' + cfg.topic;
  }

  let panel, dyn;
  function buildPanel() {
    panel = document.createElement('div');
    panel.id = 'sgb-panel';
    panel.style.cssText = 'position:fixed;left:12px;bottom:12px;z-index:2147483647;width:300px;background:#141414;color:#eee;' +
      'font:12px/1.4 system-ui,Segoe UI,sans-serif;border:1px solid #333;border-radius:10px;box-shadow:0 4px 18px rgba(0,0,0,.4);';
    panel.innerHTML =
      '<div id="sgb-head" style="display:flex;justify-content:space-between;align-items:center;padding:8px 10px;cursor:pointer;font-weight:600">' +
        '<span>👓 Glasses bridge</span><span id="sgb-mini" style="font-weight:400;color:#aaa"></span></div>' +
      '<div id="sgb-body" style="padding:0 10px 10px;display:flex;flex-direction:column;gap:7px">' +
        '<div style="display:flex;gap:6px"><button id="sgb-on" class="sgb-b"></button><button id="sgb-arm" class="sgb-b"></button></div>' +
        '<label>Folders to send (comma separated)<input id="sgb-folders" class="sgb-i"></label>' +
        '<label style="display:flex;gap:6px;align-items:center"><input id="sgb-all" type="checkbox"> Send every folder</label>' +
        '<div id="sgb-cols" style="color:#aaa"></div>' +
        '<div style="display:flex;gap:6px;align-items:center"><button id="sgb-media" class="sgb-b">Enable media keys</button><span id="sgb-mstate" style="color:#aaa"></span></div>' +
        '<div id="sgb-keys" style="display:flex;flex-direction:column;gap:3px"></div>' +
        '<label>Glasses page URL (where index.html is hosted)<input id="sgb-url" class="sgb-i" placeholder="https://your-site.netlify.app/"></label>' +
        '<div id="sgb-link" style="word-break:break-all;color:#8ab4ff"></div>' +
        '<div style="display:flex;gap:6px"><button id="sgb-copy" class="sgb-b">Copy glasses link</button><button id="sgb-test" class="sgb-b">Send test card</button></div>' +
        '<div id="sgb-info" style="color:#aaa"></div>' +
        '<div id="sgb-err" style="color:#ff7b7b"></div>' +
        '<button id="sgb-reset" class="sgb-b" style="align-self:flex-start;color:#aaa">New pairing code</button>' +
      '</div>';
    const st = document.createElement('style');
    st.textContent = '#sgb-panel .sgb-b{background:#2a2a2a;color:#eee;border:1px solid #444;border-radius:6px;padding:4px 8px;cursor:pointer;font:inherit}' +
      '#sgb-panel .sgb-b:hover{background:#363636}#sgb-panel .sgb-i{width:100%;box-sizing:border-box;margin-top:2px;background:#222;color:#eee;border:1px solid #444;border-radius:6px;padding:4px 6px;font:inherit}' +
      '#sgb-panel label{display:block;color:#ccc}';
    document.head.appendChild(st);
    document.body.appendChild(panel);
    const q = id => panel.querySelector('#' + id);
    dyn = { mini: q('sgb-mini'), body: q('sgb-body'), on: q('sgb-on'), arm: q('sgb-arm'), cols: q('sgb-cols'), mstate: q('sgb-mstate'),
      keys: q('sgb-keys'), link: q('sgb-link'), info: q('sgb-info'), err: q('sgb-err') };

    q('sgb-folders').value = cfg.folders;
    q('sgb-all').checked = cfg.allFolders;
    q('sgb-url').value = cfg.pageUrl;

    q('sgb-head').onclick = () => { cfg.collapsed = !cfg.collapsed; save(); renderPanel(); };
    dyn.on.onclick = () => { cfg.enabled = !cfg.enabled; save(); if (cfg.enabled) publish(); renderPanel(); };
    dyn.arm.onclick = () => act('arm', 'panel');
    q('sgb-folders').onchange = e => { cfg.folders = e.target.value; save(); colMapAt = 0; renderPanel(); };
    q('sgb-all').onchange = e => { cfg.allFolders = e.target.checked; save(); };
    q('sgb-url').onchange = e => { cfg.pageUrl = e.target.value.trim(); save(); renderPanel(); };
    q('sgb-media').onclick = () => enableMediaKeys();
    q('sgb-copy').onclick = () => {
      const l = glassesLink();
      if (!l) { alertLine('Paste the glasses page URL first'); return; }
      GM_setClipboard(l); alertLine('Link copied');
    };
    q('sgb-test').onclick = () => {
      const id = 'test-' + Date.now();
      cards.unshift({ id, test: true, title: 'Test card - Bashful Bunny Medium', price: '£1.00', cond: 'Very good',
        img: '', folder: 'Test', ts: Date.now(), url: '', old: false });
      while (cards.length > MAX_CARDS) cards.pop();
      idx = 0; pending = null; publish(); renderPanel();
    };
    q('sgb-reset').onclick = () => {
      if (!confirm('Make a new pairing code? You will need to reopen the new link on the glasses.')) return;
      cfg.topic = 'souk-' + rand(22); save(); cmdConn++; listenCmds(); publish(); renderPanel();
    };
  }

  let alertMsg = '', alertUntil = 0;
  function alertLine(t) { alertMsg = t; alertUntil = Date.now() + 2500; renderPanel(); setTimeout(renderPanel, 2600); }

  function renderPanel() {
    if (!panel) return;
    dyn.body.style.display = cfg.collapsed ? 'none' : 'flex';
    dyn.mini.textContent = (cfg.enabled ? (away ? 'AWAY' : cfg.armed ? 'ARMED' : 'view-only') : 'off') + ' · ' + cards.length + ' cards';
    dyn.on.textContent = cfg.enabled ? 'Bridge: On' : 'Bridge: Off';
    dyn.arm.textContent = cfg.armed ? 'ARMED (can buy)' : 'View-only';
    dyn.arm.style.background = cfg.armed ? '#7a1f1f' : '#2a2a2a';
    dyn.cols.textContent = colMap.length
      ? 'Watching: ' + colMap.map(c => c.name).join(', ')
      : (cfg.allFolders ? 'Watching all folders' : 'No matching folder column found on this page yet');
    dyn.mstate.textContent = mediaState === 'on' ? 'active' : mediaState === 'error' ? 'blocked: ' + mediaErr : 'off';

    let html = '';
    for (const a of ACTIONS) {
      const keys = Object.keys(cfg.keymap).filter(k => cfg.keymap[k] === a);
      html += '<div style="display:flex;justify-content:space-between;align-items:center;gap:6px">' +
        '<span>' + esc(ACTION_LABEL[a]) + ': <span style="color:#aaa">' + esc(keys.join(', ') || 'none') + '</span></span>' +
        '<button class="sgb-b" data-learn="' + a + '">' + (learning === a ? 'Press button…' : 'Learn') + '</button></div>';
    }
    dyn.keys.innerHTML = html;
    dyn.keys.querySelectorAll('[data-learn]').forEach(b => {
      b.onclick = () => { learning = learning === b.dataset.learn ? null : b.dataset.learn; renderPanel(); };
    });

    const l = glassesLink();
    dyn.link.textContent = l || 'Pairing code: ' + cfg.topic;
    const c = cards[idx];
    dyn.info.textContent =
      'Showing ' + (cards.length ? (idx + 1) + '/' + cards.length : '-') + (c ? ': ' + c.title.slice(0, 40) : '') +
      ' · Glasses swipes: ' + (cmdLink ? 'linked' : 'not linked') +
      ' · Updates sent: ' + pubCount +
      (isLeader ? '' : ' · PAUSED: another Souk tab is sending to the glasses') +
      (lastInput ? ' · Last button: ' + lastInput : '');
    dyn.err.textContent = Date.now() < alertUntil ? alertMsg : lastPubErr;
    dyn.err.style.color = Date.now() < alertUntil ? '#8fd18f' : '#ff7b7b';
  }

  // ---------- debug hook ----------
  unsafeWindow.__soukGlasses = {
    diag: () => ({
      cfg: Object.assign({}, cfg),
      cards: cards.map(c => ({ id: c.id, title: c.title, price: c.price, cond: c.cond, folder: c.folder })),
      idx, pending, away, columns: colMap.map(c => c.name),
      buyButtons: document.querySelectorAll(BUY_SEL).length, lastPubErr, cmdLink, mediaState, mediaErr, tickerMode, isLeader
    }),
    _cmd: m => processCmd(m),
    dumpCard: () => {
      const b = document.querySelector(BUY_SEL);
      const card = b && cardRoot(b);
      if (!card) return 'No card found';
      return { id: itemId(card), lines: (card.innerText || '').split('\n').map(s => s.trim()).filter(Boolean),
        imgs: [...card.querySelectorAll('img')].map(i => i.currentSrc || i.src) };
    }
  };

  // A timer in a Web Worker keeps ticking when Chrome throttles a background tab's own timers.
  function startTicker(fn, ms) {
    try {
      const src = 'setInterval(function(){postMessage(0)},' + ms + ');';
      const w = new Worker(URL.createObjectURL(new Blob([src], { type: 'text/javascript' })));
      w.onmessage = fn;
      w.onerror = () => { console.warn('[SGB] worker ticker blocked, using normal timer'); setInterval(fn, ms); };
      tickerMode = 'worker';
    } catch (e) {
      console.warn('[SGB] worker ticker unavailable, using normal timer', e);
      setInterval(fn, ms);
      tickerMode = 'timer';
    }
  }
  let tickerMode = '';

  // ---------- start ----------
  function start() {
    buildPanel();
    renderPanel();
    let scanQueued = false;
    new MutationObserver(() => {
      if (scanQueued) return;
      scanQueued = true;
      queueMicrotask(() => { scanQueued = false; scan(); });
    }).observe(document.body, { childList: true, subtree: true, characterData: true, attributes: true, attributeFilter: ['href', 'src'] });
    startTicker(() => { scan(); checkJump(); checkRefresh(); check3ds(); }, 250);
    setInterval(renderPanel, 2000);
    leaderTick();
    startTicker(leaderTick, 2000);
    listenCmds();
    publish();
  }
  if (document.body) start(); else window.addEventListener('DOMContentLoaded', start);
})();
