// The part of a problem's page where a visitor changes a program and runs it.
// The running happens in worker.js.
import { num, cmp } from "./num.js";
import { esc, big, code } from "./text.js";
import { scheme, lean } from "./paint.js";
import { proofFor } from "./proof.js";
import { inputs, how, write } from "./inputs.js";
import { alone, read } from "./scheme.js";
import { noProof } from "./catalog.js";
import { first } from "./board.js";
import { file, to } from "./address.js";

const DRAWS = 100, LIMIT = 60; // random inputs in one go, and seconds before a run is stopped
const PATIENCE = 3000; // milliseconds for the proved program that the answers are compared with
const many = (p) => (noProof(p) ? { runs: p.inputsRun, kind: "possible" } : { runs: DRAWS, kind: "random" }); // what the second Run button does
const count = (n) => n.toLocaleString("en-US");
const WAIT = 20000; // milliseconds for the program that is put in the box
// What stands in the box of a problem that has no program yet.
const empty = (p, entry) => `(define (${p.id} ${entry.takes.map((_, i) => "xyz"[i]).join(" ")})\n  0)`;

// `entry` is the problem's file in site/inputs.
export function tryIt(p, l, king, entry) {
  const files = [["The record's program", king, "programs"], ["The starting program", first(l), "start"]].filter(([, s]) => s)
    .map(([what, s, folder]) => [what, file(`data/${folder}/${encodeURIComponent(p.id)}.scm`), `${p.id}-${s.id}.scm`]);
  const { runs, kind } = many(p);
  return `<section class="try" data-try="${esc(p.id)}" data-facts="${esc(JSON.stringify({ id: p.id, maxSize: p.maxSize, forbids: p.forbids, severalAnswers: p.severalAnswers, sample: p.sample, module: p.module, inputsRun: p.inputsRun }))}" data-record="${esc(l.record ?? "")}" data-runs="${runs}"><h2>Try your idea</h2>
    <p>${files.length ? `This is ${king ? "the program that holds the record" : "the starting program"}. Change it and run it.` : "There is no program here yet. Write one and run it."}${noProof(p) || !files.length ? "" : " It may really take fewer steps than was proved. Proving that beats the record too."}</p>
    <label for="try-program">Program</label>
    <div class="editor"><pre aria-hidden="true"><code></code></pre><textarea id="try-program" rows="18" wrap="off" spellcheck="false" autocapitalize="off" autocomplete="off" autocorrect="off"${files.length ? " readonly" : ""}>${files.length ? "" : esc(empty(p, entry))}</textarea></div>
    <p class="unloaded" role="alert" hidden>The program did not load. <button type="button" data-load>Try again</button> If that does not help, reload the page.</p>
    <ul class="from">${files.map(([what, href, name]) => `<li>${what}: <button type="button" data-load="${esc(href)}">Load it</button> <a href="${esc(href)}" download="${esc(name)}">Download</a></li>`).join("")}</ul>
    <label for="try-input">Input <small>${esc(how(entry))}</small></label>
    <textarea id="try-input" rows="2" spellcheck="false" autocapitalize="off" autocomplete="off">${esc(p.sample)}</textarea>
    <p class="acts"><button type="button" class="btn" data-run="one">Run</button><button type="button" class="btn quiet" data-draw>Draw a random input</button><button type="button" class="btn quiet" data-run="many">Run on ${noProof(p) ? "all " : ""}${runs} ${kind} inputs</button><button type="button" class="btn quiet" data-stop hidden>Stop</button></p>
    <div class="outcome" aria-live="polite"></div>
    <p class="aside"><a href="${to("how")}#language">The language</a> is a small part of R5RS Scheme. An input can also be a calculation, such as <span class="whole">(+ 1 5)</span>.</p></section>`;
}

/* What a run shows */

// The average over all the inputs is what the checker will find, so it can be held against the record.
const beats = (r, record) => r.exact && (!record || cmp(`${r.steps}/${r.done}`, record) < 0);
const against = (r, record) => (beats(r, record) ? `${record ? `That <b class="good">beats the record</b>, ${num(record)}.` : "If it is right on all of them, it sets the record."} Send this program with the file below.`
  : `The record is ${num(record)}.`);
// A long answer is cut short.
const LONG = 1500;
const value = (text) => `<code>${esc(text.length > LONG ? `${text.slice(0, LONG)} …` : text)}</code>`;
const wrong = (r) => `The program answers ${value(r.say)}. The right answer is ${value(r.should)}.`;
const NOTHING = "No program is proved right for this problem yet, so there is nothing to compare it with.";
// `some` is false where no program is proved yet.
const answered = (r, some) => (r.right ? `<p><b class="good">Right.</b> The answer is ${value(r.say)}.</p>`
  : r.right === false ? `<p><b class="bad">Wrong.</b> ${wrong(r)}</p>`
  : r.should ? `<p><b>Can’t tell.</b> The program answers ${value(r.say)}. A right answer is ${value(r.should)}, and this problem can have more than one.</p>`
  : !some ? `<p><b>Can’t tell.</b> The program answers ${value(r.say)}. ${NOTHING}</p>`
    : `<p><b>Can’t tell.</b> The program answers ${value(r.say)}. Checking that takes too long for an input this large. Try a smaller one.</p>`);
// The line with the mistake. A press on it selects the mistake in the program.
const line = ({ at }, word = "line") => `<button type="button" data-from="${at.from}" data-to="${at.to}">${word} ${count(at.line)}</button>`;
// An input that is short enough to read, in the middle of a sentence.
const on = (r, facts) => (r.input.length > 200 ? `one of the ${facts.inputsRun > 0 ? "" : "random "}inputs` : `the input ${value(r.input)}`);
// The same for a run on random inputs, some of which can be too large to check.
function compared({ done, checked, small, other }, some) {
  if (!some) return `<b>Can’t tell</b> whether it is right. ${NOTHING}`;
  if (other) return `<b>Can’t tell</b> for ${other} of them: the proved program answers something else, and this problem can have more than one right answer.${checked ? ` Right on ${checked}.` : ""}`;
  if (checked === done) return `<b class="good">Right</b> on all ${done}.`;
  if (!checked && !small) return "<b>Can’t tell</b> whether it is right. Checking takes too long for inputs this large. Try a small one of your own.";
  return `<b class="good">Right</b> on ${[checked ? `${checked} of them` : "", small ? `${small} smaller ones` : ""].filter(Boolean).join(" and on ")}. ${checked ? `The other ${done - checked}` : `These ${done}`} are too large to check here.`;
}

export function outcome(r, facts, record) {
  const { id, maxSize } = facts;
  const all = facts.inputsRun > 0, more = `<a href="${to("submit", { problem: id })}">How to send a ${all ? "program" : "proof"}</a>`;
  if (r.problem) return `<p>${esc(r.problem)}</p>`;
  if (r.refused) return `<p><b class="bad">This program cannot run${r.at ? `.</b> ${line(r, "Line")}` : "</b>"}: ${esc(r.refused)}.</p>`;
  if (r.input !== undefined) {
    return `<p><b class="bad">${r.limit ? "Too much for this page" : r.fault ? `It stopped with an error${r.at ? ` in ${line(r)},` : ""}` : "A wrong answer"}</b> on ${on(r, facts)}. ${r.fault ? esc(r.fault) : wrong(r)}</p>
      <p><button type="button" class="btn quiet" data-use="${esc(r.input)}">Put that input in the box</button></p>`;
  }
  if (r.fault) return `<p><b class="bad">${r.limit ? "This is too much for this page." : `The program stopped with an error${r.at ? ` in ${line(r)}` : ""}.`}</b> ${esc(r.fault)}</p>`;
  const size = `<p class="aside">Size ${count(r.words)} of ${count(maxSize)} words</p>`;
  if (r.done) {
    const average = r.steps / r.done;
    return `<p class="steps-taken"><strong>${average < 1000 ? num(`${r.steps}/${r.done}`) : count(Math.round(average))}</strong> steps on average over ${r.exact ? `all ${r.done} inputs` : `these ${r.done} random inputs`}</p>
      <p>${compared(r, record)}</p>
      <p>${r.exact ? against(r, record) : `This is an estimate from ${r.done} inputs.${record ? ` The record, ${num(record)}, is the average that was proved. The real one can be lower.` : ""}`} ${more}</p>${beats(r, record) ? `<p>This is its proof.lean:</p>${code(proofFor(facts, `${r.steps}/${r.done}`), lean)}` : ""}${size}`;
  }
  return `<p class="steps-taken"><strong>${count(r.steps)}</strong> ${r.steps === 1 ? "step" : "steps"} on this input</p>${answered(r, record)}
    ${r.right === false ? "" : `<p>${record ? `The record, ${num(record)}, is an average over all inputs.` : "What counts is the average over all inputs."} ${all ? "The other Run button works out yours." : more}</p>`}${size}`;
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
  const offered = box.querySelector(".from [data-load]");
  if (kept === null && offered) await load(box, offered.dataset.load);
  else { if (kept !== null) box.querySelector("#try-program").value = kept; color(box); open(box, true); }
}

// While a program is on its way, nothing can be typed or run. The box says so in its placeholder,
// which is never a part of the text.
function open(box, on) {
  const area = box.querySelector("#try-program");
  area.readOnly = !on;
  area.placeholder = on ? "" : "Loading the program…";
  for (const b of box.querySelectorAll("[data-run], [data-load]")) b.disabled = !on;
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

const key = (id) => `your program for ${id}`;
// What a visitor wrote, or null. This page once put messages of its own into the box, and kept them
// when somebody typed there. They are not the visitor's, and an empty box is no program either.
const OURS = /^Loading the[a-z ]*…?|Loading the program…|^; The program did not load[a-zR. ]*/;
export const own = (text) => { const rest = text.replace(OURS, ""); return rest.trim() && (rest === text || rest.includes("(")) ? rest : null; };
function recall(id) { try { return own(localStorage.getItem(key(id)) ?? ""); } catch { return null; } }
function keep(id, text) { try { if (text === null) localStorage.removeItem(key(id)); else localStorage.setItem(key(id), text); } catch { /* the browser keeps nothing */ } }

async function load(box, href) {
  const area = box.querySelector("#try-program"), trouble = box.querySelector(".unloaded");
  open(box, false);
  trouble.hidden = true;
  let program = null;
  try {
    const r = await fetch(href, { signal: AbortSignal.timeout?.(WAIT) });
    if (!r.ok) throw new Error(r.status);
    program = alone(await r.text());
    read(program); // and not, say, the sign-in page of a train's network
  } catch { program = null; }
  if (!box.isConnected) return; // the page was drawn again
  if (program === null) {
    open(box, area.value !== ""); // what was in the box before is still there
    area.placeholder = "";
    trouble.hidden = false;
    trouble.querySelector("button").dataset.load = href;
    for (const b of box.querySelectorAll("[data-load]")) b.disabled = false;
    return;
  }
  area.value = program;
  area.rows = Math.min(18, Math.max(8, program.split("\n").length + 1));
  keep(box.dataset.try, null);
  color(box);
  open(box, true);
}

function run(box, many) {
  const { record, runs } = box.dataset, facts = JSON.parse(box.dataset.facts), input = box.querySelector("#try-input").value;
  const show = (r) => {
    stop();
    box.querySelector(".outcome").innerHTML = outcome(r, facts, record);
    busy(box, false);
    see(box);
  };
  stop();
  busy(box, true);
  let at = { steps: 0, done: 0, checking: false };
  const line = box.querySelector(".outcome");
  const far = () => (many ? `${at.done} of ${runs} inputs done, ${big(at.steps)} steps so far` : `${big(at.steps)} steps so far`);
  const cut = (why) => show({ problem: at.checking ? `${why}, while the answers were being checked. Run it again to see them.`
    : many && !at.done ? `${why}, before the first input was done. This problem's usual inputs are too much for this program in a browser. Try a small one of your own.`
    : many ? `${why}, with ${at.done} of ${runs} inputs done. The slow ones are missing, so there is no average to show.`
    : `${why}${at.steps ? `, after more than ${big(at.steps)} steps` : ""}. The program may need more, or it may never end.` });
  line.innerHTML = `<p aria-live="off">Running…</p>`;
  see(box);
  worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  worker.onmessage = ({ data }) => {
    if (data.result) { show(data.result); return; }
    at = { ...at, ...data.progress };
    line.firstElementChild.textContent = at.checking ? "Checking the answers…" : `Running… ${far()}`;
  };
  worker.onerror = (e) => { e.preventDefault(); show({ problem: "This run is too much for the browser, so it was stopped." }); };
  // The first program on offer is the one that holds the record, or the starting one. Both are proved.
  // A new problem has neither.
  const offered = box.querySelector(".from [data-load]"), proved = offered && new URL(offered.dataset.load, document.baseURI).href;
  worker.postMessage({ facts, program: box.querySelector("#try-program").value, proved, input: many ? null : input, draws: Number(runs), patience: PATIENCE });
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
  const input = box.querySelector("#try-input");
  if (button.dataset.run) run(box, button.dataset.run === "many");
  if (button.dataset.load && (recall(box.dataset.try) === null || confirm("Replace the program in the box? Your changes will be lost."))) load(box, button.dataset.load);
  if ("draw" in button.dataset) inputs(box.dataset.try).then((entry) => { input.value = write(entry.draw(Math.random)); });
  if (button.dataset.from) point(box.querySelector("#try-program"), Number(button.dataset.from), Number(button.dataset.to));
  if ("use" in button.dataset) { input.value = button.dataset.use; input.focus(); }
}

// Selects a piece of the program and brings it into view.
function point(area, from, to) {
  const lines = area.value.split("\n"), before = area.value.slice(0, from).split("\n");
  area.focus({ preventScroll: true });
  area.setSelectionRange(from, to);
  const tall = area.scrollHeight / lines.length, wide = area.scrollWidth / Math.max(...lines.map((x) => x.length));
  area.scrollTop = (before.length - 3) * tall;
  area.scrollLeft = (before.at(-1).length - 8) * wide;
  area.scrollIntoView({ block: "nearest" });
}

export function typed(target) {
  if (target.id !== "try-program") return;
  const box = target.closest("[data-try]");
  keep(box.dataset.try, target.value);
  color(box);
}
