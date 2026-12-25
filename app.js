// Карточки: вправо — согласовать, влево — отклонить, вверх — править.
// Содержимое приходит в адресе после «#» и уходит только в Telegram: другие адреса закрыты политикой страницы.
// Решение уходит сразу, через второго бота (курьера). Его нет или нет связи — одним ответом, когда страницу закрывают (sendData).
'use strict';

const tg = window.Telegram && window.Telegram.WebApp;
const $ = id => document.getElementById(id);
const LIMIT = 3950;                       // байт решений в одном ответе боту (предел Telegram — 4096)
const WAIT = 4000;                        // мс до автоматической отправки: успеть отменить последний свайп
const HOLD = 3000;                        // мс: переданное сразу решение ещё можно вернуть; исполняет его Джарвис на полторы секунды позже
const PATIENCE = 8000;                    // мс: сколько ждём ответа Telegram, прежде чем повторить
const GAP = 1000;                         // мс между письмами: чаще раза в секунду Telegram просит не писать
const LOST = 180000;                      // мс: решения дошли, а кнопка всё та же — значит, до Джарвиса они не добрались
const OLD = 3600000;                      // мс: решение не дошло и столько пролежало в телефоне — само не уйдёт, карточку покажем снова
const WEEK = 7 * 864e5;                   // мс: столько помним, какие карточки уже решены
const REASONS = [['no', 'Отвечать не нужно'], ['self', 'Отвечу сам'], ['wrong', 'Не подходит'], ['own', 'Своя причина']];
const QUICK = ['Короче', 'Проще', 'Без имени', 'Вежливее'];
const NAMES = {                           // подписи действий: карточка, текст для мессенджера, напоминание, неактуальные
  c: { left: 'Отклонить', up: 'Править', right: 'Согласовать' },
  m: { left: 'Отклонить', up: 'Править', right: 'Скопировать' },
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
let base = '', total = 0, items = [], made = 0;                            // made — когда сделана кнопка, с которой открыли страницу
let log = [];                             // решения по порядку: {x, act, extra}; at — когда отдали курьеру, ok — дошло, lot — согласовано списком
let offs = [];                            // отмены решений, которые курьер уже взял
let picked = {};                          // выбранный вариант ответа по карточке
let ending = 0;                           // таймер автоматической отправки
let sent = false;

const kind = x => x.y || 'c';
const named = x => NAMES[x.m ? 'm' : kind(x)];
const left = () => { const seen = new Set(log.map(r => r.x.k)); return items.filter(x => !seen.has(x.k)); };
const line = r => [r.x.k, r.act, r.x.d, ...r.extra];
const answer = rows => JSON.stringify({ d: rows.map(line) });
const waiting = () => [...offs, ...log].filter(r => !r.ok);                // ещё не у Джарвиса
const size = s => new TextEncoder().encode(s).length;
const pause = ms => new Promise(f => setTimeout(f, ms));
const buzz = (kind_, how) => { try { tg.HapticFeedback[kind_](how); } catch (e) { /* на компьютере вибрации нет */ } };

function add(...recs) {                   // решение принято: запомнить и сразу отдать курьеру
  log.push(...recs);
  told = false;
  pump();
  save();
}

// Закрыли окно, не отправив, — решения не пропадают: откроют ту же кнопку — карточки уже решены. В новой кнопке карточка появляется,
// только если решения по ней нет или Джарвис её вернул, поэтому прежнее решение забываем: оно могло дойти, а ответ потеряться.
// Решения дошли, а новой кнопки давно нет — письма курьера потерялись, и они уйдут по-старому, одним ответом.
const KEEP = 'cards';
// Отданное Джарвису помним отдельно: ключ карточки → [когда сделана кнопка, с которой решали; когда решили]. В чате может остаться старая
// кнопка, и с неё решённое предлагалось бы снова и снова. Кнопка новее — карточку вернул Джарвис, её показываем. Время кнопки не
// названо — она от прошлой версии: всё, что ждёт решения, давно под новой.
const PAST = 'past';
let past = {};
function remember() {
  const got = new Set(log.filter(r => r.ok).map(r => r.x.k)), t = Date.now(), had = k => past[k] ? past[k][0] : 0;
  for (const { k } of items) if (got.has(k)) { if (had(k) < made) past[k] = [made, t]; } else if (had(k) === made) delete past[k];
  for (const k in past) if (t - past[k][1] > WEEK) delete past[k];
  localStorage.setItem(PAST, JSON.stringify(past));
}
function recall() {                       // убрать решённое; возвращает, что убрали
  try { past = JSON.parse(localStorage.getItem(PAST)) || {}; } catch (e) { past = {}; }
  const mine = new Set(log.map(r => r.x.k)), old = items.filter(({ k }) => !mine.has(k) && (!made || past[k] && past[k][0] >= made));
  items = items.filter(x => !old.includes(x));
  total -= old.length;
  return old;
}
function save() {
  const rest = waiting().length;
  try {
    remember();
    if (rest || mark && log.length) localStorage.setItem(KEEP, JSON.stringify({ s: mark, t: Date.now(), d: log.map(line), ok: log.map(r => r.ok ? 1 : 0) }));
    else localStorage.removeItem(KEEP);
  } catch (e) { /* хранилище может быть выключено */ }
  if (tg) try { rest ? tg.enableClosingConfirmation() : tg.disableClosingConfirmation(); } catch (e) { /* старый Telegram */ }
}
function restore() {
  try {
    const was = JSON.parse(localStorage.getItem(KEEP) || '{"d":[]}'), got = was.ok || [], age = Date.now() - was.t;
    const lost = got.includes(1) && age > LOST;
    if ((was.s || '') === mark) {
      if (lost) post = null;
      was.d.forEach(([k, act, d, ...extra], i) => {
        const x = items.find(i => i.k === k && i.d === d), ok = !!got[i] && !lost;
        if (x && (ok || !post || age < OLD)) log.push({ x, act, extra, ok, at: 0 });
      });
    }
  } catch (e) { log = []; }
  told = !waiting().length;
  pump();
}

// ---------- курьер ----------
let post = null;                          // [ключ второго бота, бот Джарвиса, ключ этой кнопки]; null — решения уходят, когда закроют страницу
let mark = '';                            // ключ этой кнопки: по нему видно, что открыли ту же
let told = true;                          // страницу закрыли или свернули, и новых решений с тех пор нет
let gone = 0, soon = 0, due = 0, fails = 0;                                // когда ушло последнее письмо; таймер следующего и его время; сбои подряд
const load = Date.now();
let count = 0;

// Номер письма: повтор и опоздавшее Джарвис узнаёт по нему — в более позднем письме уже есть всё, что не дошло.
const letter = rows => ({ s: mark, n: [load, ++count], d: rows.map(line) });
async function mail(body) {
  const stop = new AbortController(), timer = setTimeout(() => stop.abort(), PATIENCE);
  try {                                   // keepalive: письмо доходит, даже если окно уже закрыли
    const r = await fetch(`https://api.telegram.org/bot${post[0]}/sendMessage`, { method: 'POST', keepalive: true, signal: stop.signal,
      body: new URLSearchParams({ chat_id: '@' + post[1], text: JSON.stringify(body), disable_notification: 'true' }) });
    return await r.json();
  } catch (e) { return {}; } finally { clearTimeout(timer); }
}
function batch() {                        // недошедшие решения, сколько помещается в одно письмо
  const rows = [];
  for (const r of waiting()) {
    if (rows.length && size(answer([...rows, r])) > LIMIT) break;
    rows.push(r);
  }
  return rows;
}
// Новое решение не ждёт ответа на прошлое письмо: связь бывает плохой, а «Вернуть» должно успеть. Быстрые свайпы едут вместе.
function pump(wait = 0) {
  const at = Math.max(Date.now() + wait, gone + GAP);
  if (!post || !waiting().length || soon && due <= at) return;
  clearTimeout(soon);
  due = at;
  soon = setTimeout(() => { soon = 0; if (post && waiting().length) give(batch()); }, at - Date.now());
}
async function give(rows) {               // одно письмо: дошло — эти решения больше не повторяем, нет — чуть позже ещё раз
  const body = letter(rows);
  if (told) body.e = 1;                   // страницу закрыли: Джарвис подведёт итог, как только всё исполнит
  gone = Date.now();
  for (const r of rows) r.at = r.at || gone;
  const a = await mail(body), limit = a.parameters && a.parameters.retry_after;
  if (a.ok) { fails = 0; for (const r of rows) r.ok = true; }
  else if (a.error_code && a.error_code !== 429 && a.error_code < 500) post = null;   // курьеру закрыли доступ: остальное — одним ответом
  else if (limit) gone = Date.now() + limit * 1000 - GAP;                  // раньше писать не дадут
  save();
  if (!a.ok) pump(Math.min(++fails * 1500, 9000));
  else if (waiting().some(r => !r.at)) pump();
}
function bye() {                          // окно закрывают или сворачивают: итог нужен сразу, недошедшее — ещё одним письмом
  if (!post || told) return null;
  told = true;
  return give(batch());
}
const fresh = r => !r.ok || Date.now() - r.at < HOLD;                      // решение ещё можно вернуть

// ---------- карточка ----------
function day(t) {
  const now = new Date(), time = [t.getHours(), t.getMinutes()].map(n => String(n).padStart(2, '0')).join(':');
  const days = Math.round((new Date(now.getFullYear(), now.getMonth(), now.getDate()) - new Date(t.getFullYear(), t.getMonth(), t.getDate())) / 864e5);
  return days === 0 ? 'сегодня, ' + time : days === 1 ? 'вчера, ' + time : t.toLocaleDateString('ru-RU', { day: 'numeric', month: 'long' });
}
const when = a => a ? day(new Date(2000 + +a.slice(0, 2), a.slice(2, 4) - 1, +a.slice(4, 6), +a.slice(6, 8), +a.slice(8, 10))) : '';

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
  const c = el('article', 'card ' + cls), s = el('div', 'scroll'), meta = el('div', 'meta'), foot = el('div', 'foot'), y = kind(x), names = named(x);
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
      p.addEventListener('click', () => { p.classList.toggle('open'); hint(s); });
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
  for (const [side, name] of [['ok', names.right], ['no', names.left || names.right], ['up', names.up]])
    if (name) c.append(el('div', 'stamp ' + side, name));
  return c;
}

const hint = s => s.parentElement.classList.toggle('more', s.scrollHeight - s.clientHeight - s.scrollTop > 6);      // ниже есть ещё текст

// ---------- показ ----------
function render() {
  clearTimeout(ending);
  const q = left(), x = q[0], stage = $('stage');
  face = g = null;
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
  hint(s);
  s.addEventListener('scroll', () => hint(s), { passive: true });
  if (window.ResizeObserver) new ResizeObserver(() => hint(s)).observe(s);      // Telegram меняет высоту окна и после показа
  const names = named(x);
  face = { c, s, names };
  $('acts').classList.toggle('two', !names.left || !names.up);
  for (const side of ['left', 'up', 'right']) {
    $(side).hidden = !names[side];
    $(side).lastElementChild.textContent = names[side];
  }
  status();
}

let fade = 0;                             // таймер: решение больше не вернуть
function status() {                       // строка под карточкой: что решено по предыдущей — всегда с её именем
  const a = $('after'), x = left()[0], last = log[log.length - 1];
  clearTimeout(fade);
  a.replaceChildren();
  if (!x) return;
  if (last) {
    const y = kind(last.x), p = el('p'), was = el('span', 'was dim'), back = el('button', 'link', 'Вернуть'), can = fresh(last), now = !can;
    const what = { a: { c: last.x.m ? (last.got ? 'текст скопирован' : 'текст пришлю в чат') : now ? 'исполняю' : 'согласовано', n: 'прочитано', s: now ? 'Неактуальные закрываю' : 'Неактуальные закрою' }[y],
      r: { c: 'отклонено', n: 'прочитано', s: 'Оставлено' }[y], e: y === 'n' ? 'поручено' : now ? 'переписываю' : 'перепишу',
      t: now ? 'отправляю ваш текст' : 'отправлю ваш текст', l: 'вернётся через 2 часа' }[last.act];
    if (y !== 's') was.append(el('span', 'name', last.lot ? `Напоминания: ${log.filter(r => r.lot === last.lot).length}` : last.x.h));
    was.append(el('span', '', y === 's' ? what : ' — ' + what));
    back.addEventListener('click', undo);
    p.append(was);
    if (can) p.append(back);
    a.append(p);
    const wait = () => { fade = setTimeout(() => fresh(last) ? wait() : status(), 300); };
    if (can && post) wait();
  }
  const same = group(x);
  if (same.length > 1) {
    const b = el('button', 'chip', `Согласовать все напоминания: ${same.length}`), chips = el('div', 'chips');
    b.addEventListener('click', () => all(same));
    chips.append(b);
    a.append(chips);
  } else if (!last) a.append(el('p', 'hint', x.o ? 'Выберите вариант и смахните вправо' : x.m ? 'Вправо — скопировать текст, влево — не нужен' :
    kind(x) === 'c' ? 'Вправо — да, влево — нет, вверх — править' : ''));
}

// Напоминания по одному контролю можно согласовать разом — но только простые: без вариантов и без замечаний к тексту.
const group = x => x.g ? left().filter(i => i.g === x.g && kind(i) === 'c' && !i.o && !i.x && !i.m) : [];

// ---------- решения ----------
// Текст для WhatsApp и Telegram отправляют руками: свайп кладёт его в буфер обмена. Телефон разрешает это не после всякого свайпа,
// поэтому тот же текст Джарвис присылает и в чат, а строка под карточкой говорит, что вышло.
function copy(text, rec) {
  const a = el('textarea', 'clip');
  a.value = text;
  a.readOnly = true;                      // иначе выезжает клавиатура
  document.body.append(a);
  a.select();
  a.setSelectionRange(0, text.length);
  try { rec.got = document.execCommand('copy'); } catch (e) { rec.got = false; }
  a.remove();
  if (!rec.got && navigator.clipboard) navigator.clipboard.writeText(text).then(() => { rec.got = true; status(); }, () => { /* придёт в чат */ });
}

function decide(act, ...extra) {
  const x = left()[0];
  if (!x || sent) return false;
  if (act === 'a' && kind(x) === 'c') {
    if (x.o && picked[x.k] == null) { shake(); note('Выберите вариант ответа'); return false; }
    if (x.x && !extra[1]) { back(); confirmHard(x); return false; }
    if (x.o) extra = extra[1] ? [picked[x.k], 1] : [picked[x.k]];
  }
  const rec = { x, act, extra };
  if (size(answer([...waiting(), rec])) > LIMIT) { back(); note('Ответ получился длинным: сначала отправьте принятые решения — «Готово»'); return false; }
  if (act === 'a' && x.m) copy(x.o ? x.o[picked[x.k]] : x.p, rec);
  add(rec);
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
  const last = log[log.length - 1];
  if (!last || !fresh(last)) return;
  const off = last.lot ? log.filter(r => r.lot === last.lot) : [last];
  log = log.filter(r => !off.includes(r));
  offs.push(...off.filter(r => r.at).map(r => ({ x: r.x, act: 'u', extra: [] })));      // курьер его уже взял — отменяем вдогонку
  add();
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
function note(text) { clearTimeout(fade); $('after').replaceChildren(el('p', 'hint', text)); }

// ---------- жесты ----------
// Куда ведут палец, решает страница, а не телефон: большой палец идёт дугой и начинает вбок, телефон считал это свайпом, и длинный текст
// не листался. Поэтому направление уточняется по ходу: повели вверх — карточка возвращается на место, а текст едет за пальцем.
let roll = 0, rolled = -1e4;              // текст едет сам после взмаха; когда он остановился
function coast(s, v) {                    // v — точек в мс; замедляется, как обычная прокрутка на iPhone
  let at = s.scrollTop, was = performance.now();
  const step = now => {
    const dt = Math.max(0, Math.min(50, now - was)), end = s.scrollHeight - s.clientHeight;
    was = now;
    at = Math.max(0, Math.min(end, at + v * dt));
    v *= .998 ** dt;
    s.scrollTop = at;
    rolled = performance.now();
    roll = s.isConnected && Math.abs(v) > .03 && (v > 0 ? at < end : at > 0) ? requestAnimationFrame(step) : 0;
  };
  roll = requestAnimationFrame(step);
}

let face = null;                          // карточка на экране: c — сама, s — её текст, names — подписи действий
let g = null;                             // жест, который идёт сейчас. axis: x — свайп, y — «править», s — листаем текст
const room = () => face.s.scrollHeight - face.s.clientHeight;
const stamps = on => face.c.querySelectorAll('.stamp').forEach(e => { e.style.opacity = Math.max(0, Math.min(1, on(e.classList))); });

function gestures() {
  const app = $('app'), far = () => Math.min(120, face.c.offsetWidth * .3), high = 96;
  const stop = e => { e.stopPropagation(); e.preventDefault(); };
  app.addEventListener('pointerdown', e => {
    if (e.button || !e.isPrimary || !face || !$('sheet').hidden) return;
    const y = e.clientY, at = face.s.scrollTop;
    g = { id: e.pointerId, x0: e.clientX, y0: y, t0: e.timeStamp, dx: 0, dy: 0, axis: '', way: [{ x: e.clientX, y, t: e.timeStamp }],
      on: face.c.contains(e.target),      // мимо карточки, с кнопок и строки под ней, — только листаем: большой палец лежит там
      low: at >= room() - 2 && performance.now() - rolled > 400,           // текст дочитан: вверх — «править»; разогнался и упёрся в конец — ещё нет
      held: !!roll, from: at, at, y1: y }; // held — касание остановило текст, это не нажатие
    cancelAnimationFrame(roll);
    roll = 0;
  });
  // Что сильнее, вбок или вверх-вниз: весь путь и последние 90 мс поровну. Сменить решение труднее, чем принять.
  function turn(e) {
    const { axis, dx, dy, on, low, way } = g;
    if (!axis && Math.hypot(dx, dy) < 9) return;
    const h = Math.abs(dx) + Math.abs(e.clientX - way[0].x), v = Math.abs(dy) + Math.abs(e.clientY - way[0].y);
    const side = axis === 'x' ? v < h * 1.25 : axis ? h > v * 1.25 : h > v;
    const now = side ? (on ? 'x' : '') : on && low && dy < 0 && face.names.up ? 'y' : room() > 1 && e.pointerType !== 'mouse' ? 's' : '';
    g.firm = now === 's' && Math.abs(dy) > 48;                             // листаем уже точно
    if (now === axis) return;
    if (!axis) try { face.c.setPointerCapture(g.id); } catch (err) { /* указатель уже отпущен */ }
    if (axis === 's') face.s.scrollTop = g.at = g.from;
    if (now === 's') g.y1 = e.clientY;    // текст трогается с места, а не прыгает к пальцу
    if (now === 'x' || now === 'y') { stamps(() => 0); face.c.classList.add('drag'); } else back();
    g.axis = now;
    g.over = false;
  }
  app.addEventListener('pointermove', e => {
    if (!g || e.pointerId !== g.id) return;
    if (e.pointerType === 'mouse' && !e.buttons) { g = null; return back(); }      // кнопку мыши отпустили мимо карточки
    const dx = g.dx = e.clientX - g.x0, dy = g.dy = e.clientY - g.y0;
    g.way.push({ x: e.clientX, y: e.clientY, t: e.timeStamp });
    while (g.way.length > 2 && e.timeStamp - g.way[0].t > 90) g.way.shift();
    if (!g.firm) turn(e);
    if (g.axis === 's') {
      face.s.scrollTop = g.at = Math.max(0, Math.min(room(), g.at + g.y1 - e.clientY));
      g.y1 = e.clientY;
    }
    if (g.axis !== 'x' && g.axis !== 'y') return;
    const x = g.axis === 'x', over = x ? Math.abs(dx) > far() : -dy > high;
    if (over !== g.over) { g.over = over; if (over) buzz('impactOccurred', 'light'); }
    face.c.style.transform = x ? `translate(${dx}px, ${Math.abs(dx) * .06}px) rotate(${dx / 26}deg)` : `translateY(${Math.min(0, dy)}px)`;
    stamps(is => x ? (is.contains('ok') ? dx : is.contains('no') ? -dx : 0) / far() : is.contains('up') ? -dy / high : 0);
  });
  const end = e => {
    if (!g || e.pointerId !== g.id) return;
    const { axis, dx, dy, t0, way, held } = g, time = Math.max(1, e.timeStamp - t0), ok = e.type !== 'pointercancel';
    const X = Math.abs(dx), a = way[0], b = way[way.length - 1], flick = d => d > 45 && d / time > .55;
    g = null;
    if (axis || held) {                   // отпускание после сдвига — не нажатие
      app.addEventListener('click', stop, { capture: true, once: true });
      setTimeout(() => app.removeEventListener('click', stop, { capture: true }), 50);
    }
    if (axis === 's') {
      const v = ok && b.t > a.t && e.timeStamp - b.t < 60 ? (a.y - b.y) / (b.t - a.t) : 0;
      rolled = performance.now();
      if (Math.abs(v) > .1) coast(face.s, Math.max(-4, Math.min(4, v)));
      return;
    }
    if (ok && axis === 'x' && X > Math.abs(dy) && (X > far() || flick(X))) return go(dx > 0 ? 'right' : 'left');
    if (axis) back();
    if (ok && axis === 'y' && (-dy > high || flick(-dy))) go('up');
  };
  app.addEventListener('pointerup', end);
  app.addEventListener('pointercancel', end);
  // Палец ведём мы: иначе окно Telegram может забрать его себе.
  app.addEventListener('touchmove', e => { if (g && Math.hypot(g.dx, g.dy) >= 9 && e.cancelable) e.preventDefault(); }, { passive: false });
}

function go(side) {
  const x = left()[0];
  if (!x || !$('sheet').hidden) return;
  if (side === 'up') { if (named(x).up) edit(x); }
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
    if (size(answer([...waiting(), { x, act: mode, extra: [val] }])) > LIMIT) {
      err.textContent = waiting().length ? 'Не поместится вместе с остальными решениями: сначала отправьте их — «Готово».' : 'Слишком длинно для отправки отсюда: сократите или опишите правку словами.';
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
    if (size(answer([...waiting(), { x, act: 'r', extra: ['own', text] }])) > LIMIT) {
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
  sheet(el('h2', '', x.m ? 'Взять текст как есть?' : 'Отправить как есть?'), box('Проверьте:', x.w.join('; ')),
    row(button('Править', '', () => { close(); edit(x); }), button(x.m ? 'Скопировать' : 'Отправить', 'main', () => { close(); decide('a', null, 1); })));
}

function all(same) {
  const ul = el('ul', 'list long');
  for (const x of same) { const li = el('li'); li.append(el('b', '', x.h), rich(el('div', 'plain'), x.p)); ul.append(li); }
  sheet(el('h2', '', `Согласовать все: ${same.length}`), ul, row(button('Отмена', '', close), button('Согласовать', 'main', () => {
    close();
    const recs = same.map(x => ({ x, act: 'a', extra: [], lot: same[0].k })), fits = size(answer([...waiting(), ...recs])) <= LIMIT;
    if (fits) add(...recs);
    render();
    if (!fits) note('Ответ получился длинным: сначала отправьте принятые решения — «Готово»');
  })));
}

// ---------- итог ----------
function finish(early) {
  const e = el('div', 'end'), n = {};
  face = g = null;
  for (const r of log) {
    const y = kind(r.x), key = r.act === 'e' ? (y === 'n' ? 'Поручить Джарвису' : 'Переписать') : r.act === 'l' ? 'Вернуть через 2 часа' :
      y === 'n' ? 'Прочитано' : y === 's' ? (r.act === 'a' ? 'Закрыть неактуальные' : 'Оставить неактуальные') : r.act === 'r' ? 'Отклонить' : r.x.m ? 'Отправите сами' : 'Отправить';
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
  const now = !!post || !waiting().length, time = now ? HOLD : WAIT;         // решения уже у Джарвиса или едут к нему
  const other = early ? button('Продолжить', '', render) : fresh(log[log.length - 1]) ? button('Вернуть', '', undo) : null;
  i.style.animationDuration = time + 'ms';
  w.append(i);
  e.append(el('h1', '', 'Решения приняты'), t);
  if (now) e.append(el('p', 'dim', 'Уже исполняю. Чем кончилось — напишу в чат.'));
  if (more > 0) e.append(el('p', 'dim', `Осталось в очереди: ${more}. Придут следующей порцией.`));
  e.append(w, row(...[other, button(now ? 'Закрыть' : 'Отправить', 'main', send)].filter(Boolean)));
  $('stage').append(e);
  hurry = 0;
  ending = setTimeout(send, time);
}

let hurry = 0;                            // сколько раз подождали последнее письмо
async function send() {
  clearTimeout(ending);
  if (sent || !log.length) return;
  if (post && waiting().length && hurry++ < 10) { ending = setTimeout(send, 300); return; }
  const rest = batch();
  sent = true;
  if (!rest.length) {                     // всё уже у Джарвиса: осталось сказать, что закрываем
    await Promise.race([bye(), pause(1200)]);
    try { tg.close(); } catch (e) { /* открыто не в Telegram */ }
    return;
  }
  const fail = () => {
    sent = false;
    for (const r of rest) r.ok = false;
    save();
    const w = $('stage').querySelector('.wait');
    if (w) w.replaceWith(el('p', 'err', 'Не отправилось. Решения сохранены: закройте окно и откройте карточки кнопкой под полем ввода.'));
  };
  post = null;                            // курьера нет или он не ответил: остаток — одним ответом
  for (const r of rest) r.ok = true;
  save();
  try { tg.sendData(mark ? JSON.stringify(letter(rest)) : answer(rest)); } catch (e) { fail(); return; }
  setTimeout(fail, 2500);                 // после отправки Telegram сам закрывает окно; ещё открыто — значит, не ушло
}

function again(old) {                     // открыли старую кнопку: всё, что под ней, уже решено
  const e = el('div', 'end');
  e.append(el('h1', '', made ? 'Эти карточки вы уже решили' : 'Кнопка устарела'),
    el('p', 'dim', made ? `Решения ушли: ${day(new Date(Math.max(...old.map(x => past[x.k][1]))))}. Следующие карточки придут в чат с новой кнопкой.`
      : 'Она от прошлой очереди. Всё, что ещё ждёт решения, есть под новой кнопкой в чате.'),
    row(button(made ? 'Показать снова' : 'Показать всё равно', '', () => { items = old; total += old.length; render(); }), button('Закрыть', 'main', () => tg && tg.close())));
  $('acts').hidden = $('after').hidden = $('head').hidden = true;
  $('stage').append(e);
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
  made = d.t || 0;
  post = d.c && typeof fetch === 'function' && typeof AbortController === 'function' ? d.c : null;
  mark = post ? post[2] : '';
  restore();
  const old = recall();
  addEventListener('pagehide', bye);      // закрыли крестиком; не успели сказать — Джарвис подождёт минуту и подведёт итог сам
  document.addEventListener('visibilitychange', () => { if (document.hidden) bye(); });
  gestures();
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
  if (old.length && !items.length) again(old); else render();
}
start();
