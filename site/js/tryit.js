// The part of a problem's page where a visitor changes a program and runs it.
// The running happens in worker.js.
import { num, cmp } from "./num.js";
import { esc, big } from "./text.js";
import { scheme } from "./paint.js";
import { INPUTS, Misread } from "./inputs.js";
import { alone } from "./scheme.js";
import { noProof } from "./catalog.js";

const DRAWS = 100, LIMIT = 60; // random inputs in one go, and seconds before a run is stopped
const many = (p) => (noProof(p) ? { runs: p.inputsRun, kind: "possible" } : { runs: DRAWS, kind: "random" }); // what the second Run button does
const count = (n) => n.toLocaleString("en-US");

export function tryIt(site, gh, { p, l, king }) {
  const files = [["The reference program", `programs/${encodeURIComponent(p.id)}.scm`, `${p.id}-reference.scm`],
    ...(king ? [["The record's program", `data/programs/${encodeURIComponent(p.id)}/${encodeURIComponent(king.id)}.scm`, `${p.id}-${king.id}.scm`]] : [])];
  const { runs, kind } = many(p);
  return `<section class="try" data-try="${esc(p.id)}" data-cap="${p.sizeCap}" data-record="${esc(l.record)}" data-runs="${runs}"><h2>Try a program</h2>
    <p>Change this program, run it, and see what it answers and how many steps it takes. It runs in your browser, with nothing to install.</p>
    <label for="try-program">Program</label>
    <div class="editor"><pre aria-hidden="true"><code></code></pre><textarea id="try-program" rows="18" wrap="off" spellcheck="false" autocapitalize="off" autocomplete="off" autocorrect="off">Loading the reference program…</textarea></div>
    <ul class="from">${files.map(([what, href, name]) => `<li>${what}: <button type="button" data-load="${esc(href)}">Load it</button> <a href="${esc(href)}" download="${esc(name)}">Download</a></li>`).join("")}</ul>
    <label for="try-input">Input <small>${esc(INPUTS[p.id].how)}</small></label>
    <textarea id="try-input" rows="2" placeholder="empty" spellcheck="false" autocapitalize="off" autocomplete="off">${esc(INPUTS[p.id].sample)}</textarea>
    <p class="acts"><button type="button" class="btn" data-run="one">Run</button><button type="button" class="btn quiet" data-draw>Draw a random input</button><button type="button" class="btn quiet" data-run="many">Run on ${noProof(p) ? "all " : ""}${runs} ${kind} inputs</button><button type="button" class="btn quiet" data-stop hidden>Stop</button></p>
    <div class="outcome" aria-live="polite"></div>
    <p class="aside">${noProof(p) ? "Every input is as likely as the others." : "Random inputs are drawn with the odds that this problem gives them."} Programs are written in <a href="${gh("blob/main/docs/submitting.md#the-language")}">a small part of R5RS Scheme, with a price for every step</a>, and a downloaded file runs in any R5RS Scheme.</p></section>`;
}

/* What a run shows */

const only = (record, all) => `The record, ${num(record)}, is an average over all inputs, and ${all ? "the other Run button works out yours" : "only a proof can beat it"}.`;
// The average over all the inputs is what the checker will find, so it can be held against the record.
const against = (average, record) => (cmp(average, record) < 0 ? `This is the exact average, and it <b class="good">beats the record</b>, ${num(record)}. The checker will find the same number, so you can send this program as it is.`
  : `This is the exact average. The record is ${num(record)}, and only a program ${cmp(average, record) ? "below that" : "that takes fewer steps"} earns points.`);
const answered = (r) => (r.right === null ? `<p><b>${esc(r.say)}</b><br>This page cannot work out whether that is right.</p>`
  : r.right ? `<p><b class="good">Right.</b> The answer is ${esc(r.say)}.</p>`
    : `<p><b class="bad">Wrong.</b> The program answers ${esc(r.say)}.${r.should ? ` The right answer is ${esc(r.should)}.` : ""}</p>`);

export function outcome(r, { id, cap, record }) {
  const all = Boolean(INPUTS[id].every), more = `<a href="#/submit/${esc(id)}">How to send a ${all ? "program" : "proof"}</a>`;
  if (r.problem) return `<p>${esc(r.problem)}</p>`;
  if (r.refused) return `<p><b class="bad">This program cannot run:</b> ${esc(r.refused)}.</p>`;
  if (r.input !== undefined) {
    return `<p><b class="bad">${r.fault ? "It stopped with an error" : "A wrong answer"}</b> on one of the ${all ? "" : "random "}inputs. ${esc(r.fault || `The program answers ${r.say}.${r.should ? ` The right answer is ${r.should}.` : ""}`)}</p>
      <p><button type="button" class="btn quiet" data-use="${esc(r.input)}">Put that input in the box</button></p>`;
  }
  if (r.fault) return `<p><b class="bad">The program stopped with an error</b>${r.steps === null ? "" : ` after ${count(r.steps)} steps`}. ${esc(r.fault)}</p>`;
  const small = (rest) => `<p class="aside">The program takes ${count(r.bytes)} of the ${count(cap)} bytes allowed${rest}.</p>`;
  if (r.done) {
    const average = r.steps / r.done;
    return `<p class="steps-taken"><strong>${average < 1000 ? num(`${r.steps}/${r.done}`) : count(Math.round(average))}</strong> steps on average over ${r.exact ? `all ${r.done} inputs` : `these ${r.done} random inputs`}</p>
      <p><b class="good">Right</b> on all ${r.done}.</p>
      <p>${r.exact ? against(`${r.steps}/${r.done}`, record) : `This is an estimate: another ${r.done} inputs would give another average, and one below the record does not beat it yet. ${only(record)}`} ${more}</p>${small("")}`;
  }
  return `<p class="steps-taken"><strong>${count(r.steps)}</strong> ${r.steps === 1 ? "step" : "steps"} on this input</p>${answered(r)}
    ${r.right === false ? "<p>A program has to be right on every input.</p>" : `<p>This is one run on one input. ${only(record, all)} ${more}</p>`}${small(`, and this run used ${count(r.memory)} ${r.memory === 1 ? "bit" : "bits"} of extra memory`)}`;
}

/* The buttons */

let worker = null, clock = null;

export function stop() {
  if (worker) worker.terminate();
  clearTimeout(clock);
  worker = null;
}

// Fetches the program for a page that was just drawn. A visitor's own changes
// are kept in this browser until they put another program in the box.
export async function start(app) {
  stop();
  const box = app.querySelector("[data-try]");
  if (!box) return;
  const kept = recall(box.dataset.try);
  if (kept === null) await load(box, box.querySelector("[data-load]").dataset.load);
  else { box.querySelector("#try-program").value = kept; color(box); }
}

// The box's own text is see-through. The same text lies under it in color and
// moves along when the box scrolls.
function color(box) {
  const area = box.querySelector("#try-program"), under = box.querySelector(".editor code");
  under.innerHTML = scheme(area.value);
  area.onscroll = () => { under.style.transform = `translate(${-area.scrollLeft}px, ${-area.scrollTop}px)`; };
  area.onscroll();
  box.querySelector(".editor").classList.add("colored");
}

const key = (id) => `program for ${id}`;
function recall(id) { try { return localStorage.getItem(key(id)); } catch { return null; } }
function keep(id, text) { try { if (text === null) localStorage.removeItem(key(id)); else localStorage.setItem(key(id), text); } catch { /* the browser keeps nothing */ } }

async function load(box, href) {
  const area = box.querySelector("#try-program");
  try {
    const r = await fetch(href);
    if (!r.ok) throw new Error(r.status);
    area.value = alone(await r.text());
    keep(box.dataset.try, null);
  } catch { area.value = "; The program did not load. Reload the page to try again."; }
  color(box);
}

function run(box, many) {
  const { try: id, cap, record, runs } = box.dataset, entry = INPUTS[id], input = box.querySelector("#try-input").value;
  const show = (r) => {
    stop();
    box.querySelector(".outcome").innerHTML = outcome(r, { id, cap: Number(cap), record });
    busy(box, false);
    see(box);
  };
  if (!many) {
    try { entry.read(input); } catch (e) {
      if (!(e instanceof Misread)) throw e;
      show({ problem: e.message });
      return;
    }
  }
  stop();
  busy(box, true);
  let at = { steps: 0, done: 0 };
  const line = box.querySelector(".outcome");
  const far = () => (many ? `${at.done} of ${runs} inputs done, ${big(at.steps)} steps so far` : `${big(at.steps)} steps so far`);
  const cut = (why) => show({ problem: many && !at.done ? `${why}, before the first input was done. The usual inputs of this problem are too much for this program and a browser. Try a small input of your own.`
    : many ? `${why}, with ${at.done} of ${runs} inputs done. The slow ones are missing, so there is no fair average to show.`
    : `${why}, after ${at.steps ? `more than ${big(at.steps)}` : "too few"} steps. The program may need more, or it may never end.` });
  line.innerHTML = `<p aria-live="off">Running…</p>`;
  see(box);
  worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  worker.onmessage = ({ data }) => {
    if (data.result) { show(data.result); return; }
    at = data.progress;
    line.firstElementChild.textContent = `Running… ${far()}`;
  };
  worker.onerror = (e) => { e.preventDefault(); show({ problem: "This run is too much for the browser, so it was stopped." }); };
  worker.postMessage({ problem: id, sizeCap: Number(cap), program: box.querySelector("#try-program").value, input: many ? null : input, draws: Number(runs) });
  clock = setTimeout(() => cut("Stopped after a minute"), LIMIT * 1000);
  box.querySelector("[data-stop]").onclick = () => cut("Stopped");
}

// On a small screen the result would appear below the edge.
const see = (box) => box.querySelector(".outcome").scrollIntoView({ block: "nearest" });

function busy(box, on) {
  for (const b of box.querySelectorAll("[data-run], [data-draw]")) b.hidden = on;
  box.querySelector("[data-stop]").hidden = !on;
}

export function click(target) {
  const box = target.closest("[data-try]"), button = target.closest("button");
  if (!box || !button) return;
  const input = box.querySelector("#try-input"), entry = INPUTS[box.dataset.try];
  if (button.dataset.run) run(box, button.dataset.run === "many");
  if (button.dataset.load && (recall(box.dataset.try) === null || confirm("Replace the program in the box? Your changes will be lost."))) load(box, button.dataset.load);
  if ("draw" in button.dataset) input.value = entry.write(entry.draw(Math.random));
  if ("use" in button.dataset) { input.value = button.dataset.use; input.focus(); }
}

export function typed(target) {
  if (target.id !== "try-program") return;
  const box = target.closest("[data-try]");
  keep(box.dataset.try, target.value);
  color(box);
}
