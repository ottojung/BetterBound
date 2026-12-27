// The front page's drawing: a record on a measuring tape, and the ideas that
// lower it one after another. The numbers are made up and stand for no problem.
const START = 1000;
export const EVENTS = [["A cleverer algorithm", 703], ["A sharper proof", 531], ["A neat trick", 392], ["A new theorem", 127]];
const FIRST = 1.1, EACH = 2.5, HOLD = 5, BACK = 1.2; // seconds: before the first event, per event, the end, winding back
const END = FIRST + EVENTS.length * EACH;
export const DONE = END + HOLD / 2, LENGTH = END + HOLD + BACK;

const part = (t, from, to) => Math.min(1, Math.max(0, (t - from) / (to - from)));
const smooth = (x) => x * x * (3 - 2 * x);
const swing = (x) => 1 + 2.7 * (x - 1) ** 3 + 1.7 * (x - 1) ** 2; // goes a little too far and comes back

// The drawing at a moment: the record, and how far each event has come. Its name
// shows up first, then the cut runs along the tape, then the piece comes loose.
export function at(t) {
  const back = smooth(part(t, END + HOLD, LENGTH));
  let record = START;
  const events = EVENTS.map(([, to], i) => {
    const s = t - FIRST - i * EACH, from = i ? EVENTS[i - 1][1] : START, cut = smooth(part(s, .75, 1.45));
    record -= (from - to) * cut;
    return { named: swing(part(s, 0, .4)) * (1 - part(back, 0, .4)), cut, loose: swing(part(s, 1.45, 1.8)) * (1 - back), glow: part(s, .1, .5) * (1 - part(s, 1.5, 2.2)) };
  });
  return { record: Math.round(record + (START - record) * back), end: (record + (START - record) * back) / START * 100, events };
}

const pieces = EVENTS.map(([name, to], i) => ({ name, x: to / 10, w: ((i ? EVENTS[i - 1][1] : START) - to) / 10 }));

// Drawn as it stands at the start, so that nothing jumps when it begins to move.
export function meter() {
  const box = ({ x, w }) => `x="${x}%" width="${w}%" y="0" height="100%"`;
  const ticks = Array.from({ length: 49 }, (_, i) => i + 1).map((i) =>
    `<line class="tick" x1="${2 * i}%" x2="${2 * i}%" y1="0" y2="${i % 10 ? i % 5 ? 24 : 38 : 100}%"/>${i % 10 ? "" : `<text class="mark" x="${2 * i}%" dx="-6" y="86%">${20 * i}</text>`}`).join("");
  return `<div class="meter" style="--end:100%"><div class="tape big" role="img" aria-label="A record falls from ${START.toLocaleString("en-US")} steps to ${EVENTS.at(-1)[1]}, step by step: ${EVENTS.map(([name]) => name.toLowerCase()).join(", ")}.">
    <div class="flag"><span class="now">Record <b>${START.toLocaleString("en-US")}</b></span>${pieces.map((p, i) => `<span class="cause" style="left:${p.x}%;width:${p.w}%;opacity:0"><b>${p.name}</b><i>${i + 1}</i></span>`).join("")}</div>
    <div class="strip"><i class="hook"></i><svg width="100%" height="100%">
      <defs><pattern id="hatch" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><line x1="0" y1="0" x2="0" y2="7"/></pattern>
        <clipPath id="rest"><rect x="0" y="0" width="100%" height="100%"/></clipPath></defs>
      ${pieces.map((p) => `<g class="off" style="opacity:0"><rect class="piece" ${box(p)}/><rect class="glow" ${box(p)}/></g>`).join("")}
      <g clip-path="url(#rest)"><rect class="live" x="0" y="0" width="100%" height="100%"/>${ticks}${pieces.map((p) => `<rect class="aim" style="opacity:0" ${box(p)}/>`).join("")}</g>
      <line class="cut" x1="100%" x2="100%" y1="-10" y2="112%"/></svg></div></div>
    <ol class="key">${pieces.map((p) => `<li style="opacity:0">${p.name}</li>`).join("")}</ol></div>`;
}

function draw(box, t) {
  const { record, end, events } = at(t), all = (s) => box.querySelectorAll(s);
  const [causes, off, glow, aim, key] = [".cause", ".off", ".glow", ".aim", ".key li"].map(all);
  box.style.setProperty("--end", `${end}%`);
  box.querySelector(".now b").textContent = record.toLocaleString("en-US");
  box.querySelector("#rest rect").setAttribute("width", `${end}%`);
  for (const x of ["x1", "x2"]) box.querySelector(".cut").setAttribute(x, `${end}%`);
  all(".mark").forEach((m, i) => { m.style.opacity = 20 * (i + 1) <= end ? 1 : 0; });
  let shift = 0;
  for (let i = events.length - 1; i >= 0; i--) {
    const e = events[i];
    shift += 7 * e.loose;
    off[i].style.transform = causes[i].style.transform = `translateX(${shift}px)`;
    off[i].style.opacity = e.cut ? 1 : 0;
    glow[i].style.opacity = aim[i].style.opacity = e.glow;
    for (const el of [causes[i], key[i]]) { el.style.opacity = Math.min(1, e.named); el.style.setProperty("--rise", `${(1 - e.named) * .8}rem`); }
  }
}

// Runs over and over while it is in view. For those who asked for less motion it
// stands at the end.
export function start(app) {
  const box = app.querySelector(".meter");
  if (!box) return;
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) { draw(box, DONE); return; }
  let t = 0, last = null, seen = false;
  const step = (now) => {
    if (!seen || !box.isConnected) { last = null; return; }
    if (last !== null) t = (t + Math.min(.1, (now - last) / 1000)) % LENGTH;
    last = now;
    draw(box, t);
    requestAnimationFrame(step);
  };
  new IntersectionObserver(([e]) => { seen = e.isIntersecting; if (seen && last === null) requestAnimationFrame(step); }).observe(box);
  draw(box, t);
}
