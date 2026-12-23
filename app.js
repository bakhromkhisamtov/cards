// Карточки: вправо — согласовать, влево — отклонить, вверх — править.
// Содержимое приходит в адресе после «#» и уходит только в Telegram (sendData): другие адреса закрыты политикой страницы.
'use strict';

const tg = window.Telegram && window.Telegram.WebApp;
const $ = id => document.getElementById(id);
const LIMIT = 4096;                       // байт в одном ответе боту (предел Telegram)
const WAIT = 4000;                        // мс до автоматической отправки: успеть отменить последний свайп
const REASONS = [['no', 'Отвечать не нужно'], ['self', 'Отвечу сам'], ['wrong', 'Не подходит'], ['own', 'Своя причина']];
const QUICK = ['Короче', 'Проще', 'Без имени', 'Вежливее'];
const NAMES = {                           // подписи действий: карточка, напоминание, неактуальные
  c: { left: 'Отклонить', up: 'Править', right: 'Согласовать' },
  n: { left: '', up: 'Поручить', right: 'Прочитано' },
  s: { left: 'Оставить', up: '', right: 'Закрыть все' },
};

function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}

// ---------- данные из адреса ----------
// Своя распаковка deflate (RFC 1951): встроенная (DecompressionStream) есть не во всех телефонах.
function inflate(src) {
  let pos = 0, have = 0, hold = 0;
  const out = [];
  const bits = n => {
    while (have < n) {
      if (pos >= src.length) throw new Error('обрыв данных');
      hold |= src[pos++] << have;
      have += 8;
    }
    const v = hold & ((1 << n) - 1);
    hold >>>= n;
    have -= n;
    return v;
  };
  const table = lens => {
    const count = new Uint16Array(16), at = new Uint16Array(17), sym = new Uint16Array(lens.length);
    for (const l of lens) count[l]++;
    count[0] = 0;
    for (let i = 1; i < 16; i++) at[i + 1] = at[i] + count[i];
    lens.forEach((l, s) => { if (l) sym[at[l]++] = s; });
    return { count, sym };
  };
  const code = t => {
    let v = 0, first = 0, index = 0;
    for (let len = 1; len < 16; len++) {
      v |= bits(1);
      const c = t.count[len];
      if (v - c < first) return t.sym[index + v - first];
      index += c;
      first = (first + c) << 1;
      v <<= 1;
    }
    throw new Error('неверный код');
  };
  const LB = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
  const LX = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
  const DB = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
  const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let last;
  do {
    last = bits(1);
    const type = bits(2);
    if (type === 0) {
      hold = have = 0;
      let n = src[pos] | src[pos + 1] << 8;
      pos += 4;
      while (n--) out.push(src[pos++]);
      continue;
    }
    if (type === 3) throw new Error('неверный блок');
    let lit, dist;
    if (type === 1) {
      lit = table([...Array(288).keys()].map(i => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8));
      dist = table(Array(30).fill(5));
    } else {
      const nl = bits(5) + 257, nd = bits(5) + 1, nc = bits(4) + 4, cl = Array(19).fill(0), lens = [];
      for (let i = 0; i < nc; i++) cl[ORDER[i]] = bits(3);
      const t = table(cl);
      while (lens.length < nl + nd) {
        const s = code(t);
        if (s < 16) lens.push(s);
        else {
          const v = s === 16 ? lens[lens.length - 1] : 0;
          for (let n = s === 16 ? 3 + bits(2) : s === 17 ? 3 + bits(3) : 11 + bits(7); n--;) lens.push(v);
        }
      }
      lit = table(lens.slice(0, nl));
      dist = table(lens.slice(nl));
    }
    for (;;) {
      const s = code(lit);
      if (s === 256) break;
      if (s < 256) { out.push(s); continue; }
      let n = LB[s - 257] + bits(LX[s - 257]);
      const d = code(dist), back = DB[d] + bits(d < 2 ? 0 : (d >> 1) - 1);
      if (back > out.length) throw new Error('неверная ссылка');
      while (n--) out.push(out[out.length - back]);
    }
  } while (!last);
  return Uint8Array.from(out);
}

function read() {
  const m = /[#&?]d=([A-Za-z0-9_-]+)/.exec(location.hash);      // Telegram дописывает к адресу свои параметры
  if (!m) return null;
  const bin = atob(m[1].replace(/-/g, '+').replace(/_/g, '/'));
  return JSON.parse(new TextDecoder('windows-1251').decode(inflate(Uint8Array.from(bin, c => c.charCodeAt(0)))));
}

// ---------- состояние ----------
let base = '', total = 0, items = [];
let log = [];                             // решения по порядку: {x, act, extra}
let picked = {};                          // выбранный вариант ответа по карточке
let ending = 0;                           // таймер автоматической отправки
let sent = false;

const kind = x => x.y || 'c';
const left = () => { const seen = new Set(log.map(r => r.x.k)); return items.filter(x => !seen.has(x.k)); };
const answer = rows => JSON.stringify({ d: rows.map(r => [r.x.k, r.act, r.x.d, ...r.extra]) });
const size = s => new TextEncoder().encode(s).length;
const buzz = (kind_, how) => { try { tg.HapticFeedback[kind_](how); } catch (e) { /* на компьютере вибрации нет */ } };

// Закрыли окно, не отправив, — решения не пропадают: при следующем открытии те же карточки уже решены.
const KEEP = 'cards';
function save() {
  try {
    if (log.length && !sent) localStorage.setItem(KEEP, answer(log)); else localStorage.removeItem(KEEP);
  } catch (e) { /* хранилище может быть выключено */ }
  if (tg) try { log.length && !sent ? tg.enableClosingConfirmation() : tg.disableClosingConfirmation(); } catch (e) { /* старый Telegram */ }
}
function restore() {
  try {
    for (const [k, act, d, ...extra] of JSON.parse(localStorage.getItem(KEEP) || '{"d":[]}').d) {
      const x = items.find(i => i.k === k && i.d === d);
      if (x) log.push({ x, act, extra });
    }
  } catch (e) { log = []; }
}

// ---------- карточка ----------
function when(a) {
  if (!a) return '';
  const t = new Date(2000 + +a.slice(0, 2), a.slice(2, 4) - 1, +a.slice(4, 6), +a.slice(6, 8), +a.slice(8, 10)), now = new Date();
  const days = Math.round((new Date(now.getFullYear(), now.getMonth(), now.getDate()) - new Date(t.getFullYear(), t.getMonth(), t.getDate())) / 864e5);
  const time = a.slice(6, 8) + ':' + a.slice(8, 10);
  return days === 0 ? 'сегодня, ' + time : days === 1 ? 'вчера, ' + time : t.toLocaleDateString('ru-RU', { day: 'numeric', month: 'long' });
}

const TAG = /\[USER=\d+\]([\s\S]*?)\[\/USER\]/g;
function rich(e, text) {                  // упоминания Битрикса — именем, ссылки — нажимаются
  let at = 0;
  for (const m of text.matchAll(/\[USER=\d+\]([\s\S]*?)\[\/USER\]|https?:\/\/[^\s<>"«»]+/g)) {
    e.append(text.slice(at, m.index));
    if (m[1] != null) e.append(el('span', 'who', m[1]));
    else e.append(link(m[0], m[0], 'who'));
    at = m.index + m[0].length;
  }
  e.append(text.slice(at));
  return e;
}
function link(text, url, cls) {
  const b = el('button', cls || 'link', text);
  if (cls) b.style.textAlign = 'left';
  b.addEventListener('click', () => { if (tg && tg.initData !== undefined && tg.openLink) tg.openLink(url); else window.open(url, '_blank', 'noopener'); });
  return b;
}
function box(name, text) {
  const e = el('div', 'box');
  e.append(el('b', '', name + ' '), text);
  return e;
}

function card(x, cls) {
  const c = el('article', 'card ' + cls), s = el('div', 'scroll'), meta = el('div', 'meta'), foot = el('div', 'foot'), y = kind(x);
  if (x.u) meta.append(el('span', 'hot', 'Срочно'));
  meta.append(el('span', 'dim', y === 'n' ? 'Напоминание' : y === 's' ? 'Порядок в очереди' : x.t + (x.e ? ', после правки' : '')));
  if (x.a) meta.append(el('span', 'dim', when(x.a)));
  s.append(meta, el('h1', '', x.h));
  if (y === 's') {
    const ul = el('ul', 'list');
    for (const [head, why] of x.r) { const li = el('li', '', head); li.append(el('div', 'dim', why)); ul.append(li); }
    s.append(el('p', 'why dim', 'Закрытые карточки никуда не отправляются.'), ul);
  } else if (y === 'n') {
    s.append(rich(el('div', 'plain'), x.p));
  } else {
    if (x.s) {                            // пояснение — три строки, чтобы сразу был виден сам ответ; нажатие раскрывает
      const p = el('p', 'why dim', x.s);
      p.addEventListener('click', () => { p.classList.toggle('open'); fit(s); });
      s.append(p);
    }
    if (x.f) {
      const dl = el('dl');
      for (const [k, v] of x.f) if (k) dl.append(el('dt', '', k), el('dd', '', v)); else dl.append(el('dd', 'wide', v));
      s.append(dl);
    }
    if (x.o) {
      const g = el('div');
      g.setAttribute('role', 'radiogroup');
      g.setAttribute('aria-label', 'Варианты ответа');
      x.o.forEach((o, i) => {
        const b = el('button', 'pick');
        b.setAttribute('role', 'radio');
        b.setAttribute('aria-checked', picked[x.k] === i);
        b.append(rich(el('span'), o));
        b.addEventListener('click', () => {
          picked[x.k] = i;
          g.querySelectorAll('.pick').forEach((e, j) => e.setAttribute('aria-checked', j === i));
          buzz('selectionChanged');
          status();
        });
        g.append(b);
      });
      s.append(g);
    } else if (x.p) s.append(rich(el('div', 'say'), x.p));
    if (x.w) s.append(box('Проверьте:', x.w.join('; ')));
    if (x.n) s.append(box('Разговор продолжился.', x.n));
  }
  if (x.l) foot.append(link('Открыть в Битриксе', base + x.l));
  if (y !== 's') {
    const b = el('button', 'link later', 'Позже');
    b.addEventListener('click', () => decide('l'));
    foot.append(b);
  }
  c.append(s, foot);
  for (const [side, name] of [['ok', NAMES[y].right], ['no', NAMES[y].left || NAMES[y].right], ['up', NAMES[y].up]])
    if (name) c.append(el('div', 'stamp ' + side, name));
  return c;
}

const fit = s => s.classList.toggle('long', s.scrollHeight > s.clientHeight + 1);      // длинная карточка листается пальцем

// ---------- показ ----------
function render() {
  clearTimeout(ending);
  const q = left(), x = q[0], stage = $('stage');
  stage.querySelectorAll('.card:not(.out), .end').forEach(e => e.remove());
  $('acts').hidden = $('after').hidden = $('head').hidden = !x;
  $('done').hidden = !log.length;
  $('done').textContent = `Готово (${log.length})`;
  if (!x) return finish();
  $('count').textContent = `${log.length + 1} из ${items.length}`;
  $('bar').style.transform = `scaleX(${log.length / items.length})`;
  if (q[1]) stage.prepend(card(q[1], 'next'));
  const c = card(x, 'top');
  stage.append(c);
  const s = c.querySelector('.scroll');
  fit(s);
  drag(c, s, x);
  const names = NAMES[kind(x)];
  $('acts').classList.toggle('two', !names.left || !names.up);
  for (const side of ['left', 'up', 'right']) {
    $(side).hidden = !names[side];
    $(side).lastElementChild.textContent = names[side];
  }
  status();
}

function status() {                       // строка под карточкой: что решено по предыдущей — всегда с её именем
  const a = $('after'), x = left()[0], last = log[log.length - 1];
  a.replaceChildren();
  if (!x) return;
  if (last) {
    const y = kind(last.x), p = el('p'), was = el('span', 'was dim'), back = el('button', 'link', 'Вернуть');
    const what = { a: { c: 'согласовано', n: 'прочитано', s: 'Неактуальные закрою' }[y], r: { c: 'отклонено', n: 'прочитано', s: 'Оставлено' }[y],
      e: y === 'n' ? 'поручено' : 'перепишу', t: 'отправлю ваш текст', l: 'вернётся через 2 часа' }[last.act];
    if (y !== 's') was.append(el('span', 'name', last.x.h));
    was.append(el('span', '', y === 's' ? what : ' — ' + what));
    back.addEventListener('click', undo);
    p.append(was, back);
    a.append(p);
  }
  const same = group(x);
  if (same.length > 1) {
    const b = el('button', 'chip', `Согласовать все напоминания: ${same.length}`), chips = el('div', 'chips');
    b.addEventListener('click', () => all(same));
    chips.append(b);
    a.append(chips);
  } else if (!last) a.append(el('p', 'hint', x.o ? 'Выберите вариант и смахните вправо' : kind(x) === 'c' ? 'Вправо — да, влево — нет, вверх — править' : ''));
}

// Напоминания по одному контролю можно согласовать разом — но только простые: без вариантов и без замечаний к тексту.
const group = x => x.g ? left().filter(i => i.g === x.g && kind(i) === 'c' && !i.o && !i.x) : [];

// ---------- решения ----------
function decide(act, ...extra) {
  const x = left()[0];
  if (!x || sent) return false;
  if (act === 'a' && kind(x) === 'c') {
    if (x.o && picked[x.k] == null) { shake(); note('Выберите вариант ответа'); return false; }
    if (x.x && !extra[1]) { back(); confirmHard(x); return false; }
    if (x.o) extra = extra[1] ? [picked[x.k], 1] : [picked[x.k]];
  }
  const rec = { x, act, extra };
  if (size(answer([...log, rec])) > LIMIT) { back(); note('Ответ получился длинным: сначала отправьте принятые решения — «Готово»'); return false; }
  log.push(rec);
  save();
  const c = $('stage').querySelector('.card.top');
  if (c) {
    c.classList.remove('drag', 'top');
    c.classList.add('out');
    const way = { a: 'translate(130%, 0) rotate(14deg)', r: 'translate(-130%, 0) rotate(-14deg)', l: 'translateY(40%) scale(.9)' }[act] || 'translateY(-110%)';
    requestAnimationFrame(() => { c.style.transform = way; });
    setTimeout(() => c.remove(), 280);
  }
  buzz('impactOccurred', act === 'r' ? 'light' : 'medium');
  render();
  return true;
}
function undo() {
  const r = log.pop();
  if (!r) return;
  save();
  render();
}
function back() {                         // вернуть карточку на место
  const c = $('stage').querySelector('.card.top');
  if (!c) return;
  c.classList.remove('drag');
  c.style.transform = '';
  c.querySelectorAll('.stamp').forEach(s => { s.style.opacity = 0; });
}
function shake() { back(); buzz('notificationOccurred', 'warning'); }
function note(text) { $('after').replaceChildren(el('p', 'hint', text)); }

// ---------- жесты ----------
function drag(c, s, x) {
  const names = NAMES[kind(x)], stamp = k => c.querySelector('.stamp.' + k);
  let id = null, x0, y0, t0, dx = 0, dy = 0, axis = '', over = false;
  const far = () => Math.min(120, c.offsetWidth * .3), high = 96;
  const reset = () => { id = null; axis = ''; dx = dy = 0; over = false; };
  c.addEventListener('pointerdown', e => {
    if (id !== null || e.button || c.classList.contains('out')) return;
    id = e.pointerId; x0 = e.clientX; y0 = e.clientY; t0 = e.timeStamp;
  });
  c.addEventListener('pointermove', e => {
    if (e.pointerId !== id) return;
    if (e.pointerType === 'mouse' && !e.buttons) { reset(); return back(); }      // кнопку мыши отпустили мимо карточки
    dx = e.clientX - x0;
    dy = e.clientY - y0;
    if (!axis) {
      if (Math.hypot(dx, dy) < 9) return;
      if (Math.abs(dx) > Math.abs(dy)) axis = 'x';
      else if (dy < 0 && names.up && s.scrollTop + s.clientHeight >= s.scrollHeight - 2) axis = 'y';
      else { reset(); return; }
      try { c.setPointerCapture(id); } catch (err) { /* указатель уже отпущен */ }
      c.classList.add('drag');
    }
    const now = axis === 'x' ? Math.abs(dx) > far() : -dy > high;
    if (now !== over) { over = now; if (now) buzz('impactOccurred', 'light'); }
    if (axis === 'x') {
      c.style.transform = `translate(${dx}px, ${Math.abs(dx) * .06}px) rotate(${dx / 26}deg)`;
      stamp('ok').style.opacity = Math.max(0, Math.min(1, dx / far()));
      stamp('no').style.opacity = Math.max(0, Math.min(1, -dx / far()));
    } else {
      c.style.transform = `translateY(${Math.min(0, dy)}px)`;
      stamp('up').style.opacity = Math.max(0, Math.min(1, -dy / high));
    }
  });
  const end = e => {
    if (e.pointerId !== id) return;
    const speed = Math.max(1, e.timeStamp - t0), was = axis, X = dx, Y = dy, cancel = e.type === 'pointercancel';
    reset();
    if (!was) return;
    c.addEventListener('click', stop, { capture: true, once: true });      // отпускание после сдвига — не нажатие
    setTimeout(() => c.removeEventListener('click', stop, { capture: true }), 50);
    if (!cancel && was === 'x' && (Math.abs(X) > far() || Math.abs(X) > 45 && Math.abs(X) / speed > .55)) return go(X > 0 ? 'right' : 'left');
    if (!cancel && was === 'y' && (-Y > high || -Y > 45 && -Y / speed > .55)) { back(); return go('up'); }
    back();
  };
  const stop = e => { e.stopPropagation(); e.preventDefault(); };
  c.addEventListener('pointerup', end);
  c.addEventListener('pointercancel', end);
  // Взмах вверх у нижнего края длинного текста — тоже «править».
  if (names.up) {
    let from = null;
    s.addEventListener('touchstart', e => { from = s.classList.contains('long') && s.scrollTop + s.clientHeight >= s.scrollHeight - 2 ? e.touches[0].clientY : null; }, { passive: true });
    s.addEventListener('touchend', e => { if (from !== null && from - e.changedTouches[0].clientY > high) go('up'); from = null; }, { passive: true });
  }
}

function go(side) {
  const x = left()[0];
  if (!x || !$('sheet').hidden) return;
  if (side === 'up') { if (NAMES[kind(x)].up) edit(x); }
  else if (side === 'left' && kind(x) === 'c') refuse(x);
  else decide(side === 'right' ? 'a' : 'r');
}

// ---------- лист снизу ----------
let onClose = null;                       // что сделать, когда лист закроют любым способом
function sheet(...parts) {
  const s = $('sheet');
  s.replaceChildren(...parts);
  s.hidden = $('veil').hidden = false;
  buttonBack(true);
}
function close() {
  $('sheet').hidden = $('veil').hidden = true;
  if (document.activeElement) document.activeElement.blur();
  buttonBack(false);
  const then = onClose;
  onClose = null;
  if (then) then();
}
function buttonBack(on) { if (tg && tg.BackButton) try { on ? tg.BackButton.show() : tg.BackButton.hide(); } catch (e) { /* старый Telegram */ } }
function button(text, cls, fn) { const b = el('button', 'btn ' + cls, text); b.addEventListener('click', fn); return b; }
function row(...b) { const r = el('div', 'row'); r.append(...b); return r; }

const plain = text => text.replace(TAG, '@$1');                            // [USER=1]Имя[/USER] → @Имя и обратно
function tagged(text, was) {
  const names = [...was.matchAll(TAG)].sort((a, b) => b[1].length - a[1].length);
  for (const m of names) text = text.split('@' + m[1]).join(m[0]);
  return text;
}

function edit(x) {
  const n = kind(x) === 'n', own = !n && !x.q, area = el('textarea'), err = el('p', 'err'), quick = el('div', 'quick');
  let mode = 'e', drafts = { e: '', t: plain(x.o ? x.o[picked[x.k] || 0] : x.p) };
  const ok = button('', 'main', () => {
    const text = area.value.trim();
    if (!text) { focus(); return; }
    const val = mode === 't' ? tagged(text, x.o ? x.o.join('\n') : x.p) : text;
    if (size(answer([...log, { x, act: mode, extra: [val] }])) > LIMIT) {
      err.textContent = log.length ? 'Не поместится вместе с остальными решениями: сначала отправьте их — «Готово».' : 'Слишком длинно для отправки отсюда: сократите или опишите правку словами.';
      err.hidden = false;
      return;
    }
    close();
    decide(mode, val);
  });
  const focus = () => area.focus({ preventScroll: true });               // иначе вместе с листом уезжает вся страница
  const show = () => {
    area.value = drafts[mode];
    area.placeholder = n ? 'Например: напиши его руководителю' : 'Например: убери про сроки и напиши короче';
    area.setAttribute('aria-label', mode === 't' ? 'Текст, который уйдёт как есть' : 'Что сделать');
    ok.textContent = mode === 't' ? 'Отправить так' : n ? 'Поручить' : 'Переписать';
    ok.disabled = !area.value.trim();
    quick.hidden = mode === 't' || n;
    err.hidden = true;
  };
  area.addEventListener('input', () => { drafts[mode] = area.value; ok.disabled = !area.value.trim(); err.hidden = true; });
  for (const q of QUICK) {
    const b = el('button', 'chip', q);
    b.addEventListener('click', () => {
      const v = area.value.trim();
      area.value = v ? v.replace(/[.,;]$/, '') + ', ' + q.toLowerCase() : q;
      area.dispatchEvent(new Event('input'));
    });
    quick.append(b);
  }
  const parts = [el('h2', '', n ? 'Что поручить Джарвису?' : x.h)];
  if (own) {
    const tabs = el('div', 'tabs');
    tabs.setAttribute('role', 'tablist');
    for (const [m, name] of [['e', 'Что изменить'], ['t', 'Свой текст']]) {
      const b = el('button', '', name);
      b.setAttribute('role', 'tab');
      b.setAttribute('aria-selected', m === mode);
      b.addEventListener('click', () => {
        mode = m;
        [...tabs.children].forEach(t => t.setAttribute('aria-selected', t === b));
        show();
        focus();
      });
      tabs.append(b);
    }
    parts.push(tabs);
  }
  sheet(...parts, area, quick, err, row(button('Отмена', '', close), ok));
  show();
  focus();
}

// Почему отклоняете — спрашиваем до того, как карточка уйдёт: кнопки под следующей карточкой принимали за её собственные.
const whys = {};                          // начатый текст причины по карточке: закрытый случайно лист его не теряет
function refuse(x) {
  const c = $('stage').querySelector('.card.top'), g = el('div', 'grid'), quiet = (text, fn) => { const b = el('button', 'link', text); b.addEventListener('click', fn); return b; };
  c.classList.remove('drag');
  c.style.transform = 'translateX(-4%) rotate(-2deg)';
  c.querySelectorAll('.stamp').forEach(s => { s.style.opacity = +s.classList.contains('no'); });
  for (const [key, name] of REASONS) g.append(button(name, '', () => { if (key === 'own') explain(x); else { close(); decide('r', key); } }));
  const last = row(quiet('Отмена', close), quiet('Без причины', () => { close(); decide('r'); }));
  last.classList.add('ends');
  sheet(el('h2', '', 'Почему отклоняете?'), el('p', 'dim', x.h), g, last);
  onClose = back;
}
function explain(x) {                     // своими словами: на этом Джарвис учится
  const area = el('textarea'), err = el('p', 'err');
  const ok = button('Отклонить', 'main', () => {
    const text = area.value.trim();
    if (size(answer([...log, { x, act: 'r', extra: ['own', text] }])) > LIMIT) {
      err.textContent = 'Не поместится вместе с остальными решениями: сократите или сначала отправьте их — «Готово».';
      err.hidden = false;
      return;
    }
    close();
    decide('r', 'own', text);
  });
  const check = () => { whys[x.k] = area.value; ok.disabled = !area.value.trim(); err.hidden = true; };
  area.value = whys[x.k] || '';
  area.maxLength = 500;
  area.placeholder = 'Например: этим занимается другой отдел, такое мне не показывай';
  area.setAttribute('aria-label', 'Почему карточка не подошла');
  area.addEventListener('input', check);
  check();
  sheet(el('h2', '', 'Почему отклоняете?'), el('p', 'dim', x.h), area,
    el('p', 'dim small', 'Учту сразу, а вечером сделаю правило, если случай не разовый.'), err, row(button('Назад', '', () => refuse(x)), ok));
  area.focus({ preventScroll: true });
}

function confirmHard(x) {
  sheet(el('h2', '', 'Отправить как есть?'), box('Проверьте:', x.w.join('; ')),
    row(button('Править', '', () => { close(); edit(x); }), button('Отправить', 'main', () => { close(); decide('a', null, 1); })));
}

function all(same) {
  const ul = el('ul', 'list long');
  for (const x of same) { const li = el('li'); li.append(el('b', '', x.h), rich(el('div', 'plain'), x.p)); ul.append(li); }
  sheet(el('h2', '', `Согласовать все: ${same.length}`), ul, row(button('Отмена', '', close), button('Согласовать', 'main', () => {
    close();
    for (const x of same) log.push({ x, act: 'a', extra: [] });
    if (size(answer(log)) > LIMIT) log.splice(-same.length);
    save();
    render();
  })));
}

// ---------- итог ----------
function finish(early) {
  const e = el('div', 'end'), n = {};
  for (const r of log) {
    const y = kind(r.x), key = r.act === 'e' ? (y === 'n' ? 'Поручить Джарвису' : 'Переписать') : r.act === 'l' ? 'Вернуть через 2 часа' :
      y === 'n' ? 'Прочитано' : y === 's' ? (r.act === 'a' ? 'Закрыть неактуальные' : 'Оставить неактуальные') : r.act === 'r' ? 'Отклонить' : 'Отправить';
    n[key] = (n[key] || 0) + (y === 's' && r.act === 'a' ? r.x.r.length : 1);
  }
  $('stage').querySelectorAll('.card:not(.out), .end').forEach(c => c.remove());
  $('acts').hidden = $('after').hidden = $('head').hidden = true;
  if (!log.length) {
    e.append(el('h1', '', 'Всё разобрано'), el('p', 'dim', 'Новые карточки появятся в чате.'), row(button('Закрыть', 'main', () => tg && tg.close())));
    $('stage').append(e);
    return;
  }
  const t = el('table'), b = el('tbody');
  for (const k in n) { const r = el('tr'); r.append(el('td', '', k), el('td', '', n[k])); b.append(r); }
  t.append(b);
  const more = left().filter(x => kind(x) !== 's').length + total - items.length, w = el('div', 'wait'), i = el('i');
  w.append(i);
  e.append(el('h1', '', 'Решения приняты'), t);
  if (more > 0) e.append(el('p', 'dim', `Осталось в очереди: ${more}. Придут следующей порцией.`));
  e.append(w, row(button(early ? 'Продолжить' : 'Вернуть', '', early ? render : undo), button('Отправить', 'main', send)));
  $('stage').append(e);
  ending = setTimeout(send, WAIT);
}

function send() {
  clearTimeout(ending);
  if (sent || !log.length) return;
  const fail = () => {
    sent = false;
    save();
    const w = $('stage').querySelector('.wait');
    if (w) w.replaceWith(el('p', 'err', 'Не отправилось. Решения сохранены: закройте окно и откройте карточки кнопкой под полем ввода.'));
  };
  sent = true;
  save();
  try { tg.sendData(answer(log)); } catch (e) { fail(); return; }
  setTimeout(fail, 2500);                 // после отправки Telegram сам закрывает окно; ещё открыто — значит, не ушло
}

// ---------- запуск ----------
function start() {
  const dark = () => document.documentElement.classList.toggle('dark', tg && tg.platform !== 'unknown' ? tg.colorScheme === 'dark' : matchMedia('(prefers-color-scheme: dark)').matches);
  dark();
  matchMedia('(prefers-color-scheme: dark)').addEventListener('change', dark);
  if (tg) {
    for (const f of [() => tg.ready(), () => tg.expand(), () => tg.disableVerticalSwipes(), () => tg.onEvent('themeChanged', dark), () => tg.BackButton.onClick(close)])
      try { f(); } catch (e) { /* в старом Telegram этого нет — карточки работают и так */ }
  }
  let d = null, bad = false;
  try { d = read(); } catch (e) { bad = true; }
  if (!d) {
    const e = el('div', 'end');
    e.append(el('h1', '', bad ? 'Не удалось открыть' : 'Карточек нет'), el('p', 'dim', 'Откройте карточки кнопкой под полем ввода в чате с Джарвисом.'));
    $('stage').append(e);
    $('acts').hidden = $('after').hidden = $('head').hidden = true;
    return;
  }
  base = d.b;
  total = d.n;
  items = d.i;
  restore();
  $('left').addEventListener('click', () => go('left'));
  $('up').addEventListener('click', () => go('up'));
  $('right').addEventListener('click', () => go('right'));
  $('done').addEventListener('click', () => { clearTimeout(ending); finish(true); });
  $('veil').addEventListener('click', close);
  // Пока лист выезжает, нажатия не считаются: второе касание по «Отклонить» попадало бы в кнопку, которая появилась под пальцем.
  $('sheet').addEventListener('click', e => { if (e.currentTarget.getAnimations && e.currentTarget.getAnimations().length) { e.stopPropagation(); e.preventDefault(); } }, true);
  addEventListener('keydown', e => {
    if (!$('sheet').hidden) { if (e.key === 'Escape') close(); return; }
    const side = { ArrowLeft: 'left', ArrowRight: 'right', ArrowUp: 'up' }[e.key];
    if (side) { e.preventDefault(); go(side); } else if (e.key === 'Backspace') undo();
  });
  render();
}
start();
