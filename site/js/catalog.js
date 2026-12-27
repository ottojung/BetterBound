// The catalog: every problem as one line, and the ways to narrow the list down.
// The address holds the search and the filters, so a narrowed list can be shared.
import { ratio, num, plain } from "./num.js";
import { esc, day, count } from "./text.js";
import { long } from "./long.js";

export const WINS = { program: "A cleverer program", proof: "A theorem", both: "Either" };
export const STATES = { open: "No record yet", start: "Not beaten yet", beaten: "Beaten" };
const PROOFS = { none: "Not needed", yours: "Needed" };
const SORTS = { "": "Suggested order", newest: "Newest record", quiet: "Fewest submissions", title: "A to Z" };
const PAGE = 40;    // rows shown before "Show more"
const TOPICS = 15;  // topics to choose from before "More topics"
export const FEW = 8; // up to this many problems, a plain list needs no filters

// Whether a kind of progress could help: a problem marked "both" answers to either.
const helps = (e, win) => e.win === win || e.win === "both";

// The forms in .github/ISSUE_TEMPLATE.
export const newIssue = (site, form) => `https://github.com/${site.repository}/issues/new?template=${form}.yml`;

// A problem with so few inputs that Lean runs a program on all of them, and nobody has to
// write a proof.
export const noProof = (p) => p.inputsRun > 0;

// The short facts under a problem's name; the search finds them too.
const FIRST = "Good first problem";
const kinds = (e) => [e.topic, ...(e.win === "program" ? [] : ["A theorem would help"]), ...e.rules, ...(noProof(e) ? ["No proof needed"] : []), ...(e.first ? [FIRST] : [])];

// The lines of data/problems.json, with what the filters go by and the text that a search looks at.
export function entries(lines) {
  return lines.map((p) => ({ ...p, state: p.king ? "beaten" : p.record === null ? "open" : "start", proof: noProof(p) ? "none" : "yours",
    text: `${p.id} ${p.title} ${p.plain} ${kinds(p).join(" ")}`.toLowerCase() }));
}

// The search and the choices in an address. A choice that is not there counts as none, so a mistyped
// address shows all problems.
export function parse(query, list) {
  const q = new URLSearchParams(query || "");
  const one = (key, choices) => { const v = (q.get(key) || "").toLowerCase(); return choices.find((c) => c.toLowerCase() === v) || ""; };
  return { q: q.get("q") || "", topic: one("topic", list.map((e) => e.topic)), win: one("win", ["program", "proof"]),
    state: one("state", Object.keys(STATES)), proof: one("proof", Object.keys(PROOFS)), sort: one("sort", Object.keys(SORTS)) };
}

export function address(f) {
  const q = new URLSearchParams(Object.entries(f).filter(([, v]) => v));
  return `#/problems${q.size ? `?${q}` : ""}`;
}

// What a choice asks of a problem, for each group of choices.
const asks = { win: helps, state: (e, v) => e.state === v, proof: (e, v) => e.proof === v, topic: (e, v) => e.topic === v };
const KEYS = Object.keys(asks);
const terms = (f) => f.q.toLowerCase().split(/\s+/).filter(Boolean);

export function select(list, f) {
  const words = terms(f), out = list.filter((e) => words.every((t) => e.text.includes(t)) && KEYS.every((k) => !f[k] || asks[k](e, f[k])));
  const newest = (e) => (e.king ? e.king.recordedAt : "");
  if (f.sort === "newest") out.sort((a, b) => (newest(a) < newest(b) ? 1 : newest(a) > newest(b) ? -1 : 0));
  if (f.sort === "quiet") out.sort((a, b) => a.submissions - b.submissions);
  if (f.sort === "title") out.sort((a, b) => ORDER.compare(a.title, b.title));
  return out;
}
const ORDER = new Intl.Collator("en");

// How much of the starting number is left, as a short piece of the tape.
function gauge(e) {
  if (e.state === "open") return `<div class="gauge"><small>${STATES.open}</small></div>`;
  const left = 100 * ratio(e.record, e.start);
  const note = e.state === "beaten" ? `${esc(e.king.account)}, ${day(e.king.recordedAt)}` : "";
  return `<div class="gauge ${e.state}"><span aria-hidden="true"><i style="width:${left}%"></i></span>
    <small>${note || `<span class="sr">${STATES[e.state]}</span>`}</small></div>`;
}

function row(e) {
  return `<li class="row">
    <div class="about"><h3><a href="#/problem/${esc(e.id)}">${esc(e.title)}</a></h3>
      <p>${esc(e.plain)}</p><p class="kinds">${kinds(e).map((k) => `<span>${esc(k)}</span>`).join("")}</p></div>
    ${gauge(e)}
    <div class="now"><b>${e.state === "open" ? "Open" : num(e.record)}</b><small>${e.state === "open" ? "the first program sets it" : e.state === "beaten" ? `down from ${num(e.start)}` : ""}</small></div></li>`;
}

export function rows(list) {
  const { html, more } = long(list, row, PAGE, PAGE);
  return `<div class="listing"><div class="rowhead" aria-hidden="true"><span>Problem</span><span>Compared with the start</span><span>Average steps</span></div>
    <ol class="rows-list">${html}</ol>
    ${more}</div>`;
}

export function topics(list) {
  const n = new Map();
  for (const e of list) n.set(e.topic, (n.get(e.topic) || 0) + 1);
  return [...n].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
}

// How many problems each choice would show, given the choices in the other groups.
function counts(list, f) {
  const words = terms(f), n = Object.fromEntries(KEYS.map((k) => [k, new Map([["", 0]])]));
  const add = (k, v) => n[k].set(v, (n[k].get(v) || 0) + 1);
  for (const e of list) {
    if (!words.every((t) => e.text.includes(t))) continue;
    const no = KEYS.filter((k) => f[k] && !asks[k](e, f[k]));
    if (no.length > 1) continue;
    for (const k of no.length ? no : KEYS) {
      add(k, "");
      if (k !== "win") add(k, e[k]);
      else for (const v of ["program", "proof"]) if (helps(e, v)) add(k, v);
    }
  }
  return n;
}

// One group of choices. The numbers say how many problems each choice would show.
function group(n, f, key, legend, choices) {
  const option = ([value, label]) => {
    const found = n[key].get(value) || 0;
    return `<label${found ? "" : ' class="none-left"'}><input type="radio" name="${key}" value="${esc(value)}"${value ? "" : ' class="all"'} data-filter${f[key] === value ? " checked" : ""}>
      <span>${esc(label)}</span>${value ? `<small>${found.toLocaleString("en-US")}</small>` : ""}</label>`;
  };
  const first = [["", "All"], ...choices.slice(0, TOPICS)], rest = choices.slice(TOPICS), at = rest.findIndex(([v]) => v === f[key]);
  if (at >= 0) first.push(...rest.splice(at, 1));
  return `<fieldset><legend>${legend}</legend>${first.map(option).join("")}${rest.length ? `<details><summary>${count(rest.length, "more topic")}</summary>${rest.map(option).join("")}</details>` : ""}</fieldset>`;
}

export function filters(list, f) {
  const n = counts(list, f), used = (key, names) => Object.entries(names).filter(([k]) => list.some((e) => e[key] === k));
  const wins = Object.entries(WINS).filter(([k]) => k !== "both" && list.some((e) => helps(e, k)));
  return group(n, f, "win", "What would help", wins)
    + group(n, f, "state", "Record", used("state", STATES))
    + group(n, f, "proof", "Proof", used("proof", PROOFS))
    + group(n, f, "topic", "Topic", topics(list).map(([t]) => [t, t]));
}

export function results(list, f) {
  const found = select(list, f), narrowed = f.q || f.topic || f.win || f.state || f.proof;
  const said = `<p class="found" role="status">${narrowed ? `${count(found.length, "problem")} of ${list.length.toLocaleString("en-US")}` : count(list.length, "problem")}
    ${narrowed ? `<a href="#/problems">Clear the filters</a>` : ""}</p>`;
  return said + (found.length ? rows(found)
    : `<div class="empty"><p><b>No problem matches.</b> Try another word or clear the filters.</p></div>`);
}

// Boards that take nothing new any more, because the problem had a mistake.
function closedList(site) {
  if (!site.closed.length) return "";
  return `<div class="wrap block"><h2>Closed boards</h2>
    <p class="lede">These problems had a mistake. Their records stay. <a href="#/rules">Why</a></p>
    <ol class="news">${site.closed.map((c) => `<li><time datetime="${esc(c.closedAt)}">${day(c.closedAt)}</time>
      <p><a href="#/problem/${esc(c.id)}">${esc(c.title)}</a></p>${c.record === null ? "" : `<b>${num(c.record)}<small>average steps</small></b>`}</li>`).join("")}</ol></div>`;
}

export function catalog(site, list, query) {
  const f = parse(query, list), many = list.length > FEW;
  const sorts = Object.entries(SORTS).map(([v, t]) => `<option value="${v}"${v === f.sort ? " selected" : ""}>${t}</option>`).join("");
  return { title: "Problems", html: `
  <section class="band slim"><div class="wrap"><h1>Problems</h1>
    <p class="intro">New here? Take <a href="${esc(address({ q: "good first" }))}">a good first problem</a>, or <a href="${esc(address({ proof: "none" }))}">one that needs no proof</a>.</p>
    ${many ? `<div class="seek"><label class="sr" for="seek">Search the problems</label>
      <input id="seek" type="search" name="q" data-filter value="${esc(f.q)}" placeholder="Search by name, topic or task" autocomplete="off">
      <label class="sr" for="sort">Order</label><select id="sort" name="sort" data-filter>${sorts}</select></div>` : ""}</div></section>
  <div class="wrap block catalog${many ? " many" : ""}">
    ${many ? `<div class="rail"><button type="button" class="btn quiet" data-rail aria-expanded="false" aria-controls="filters">Filters</button>
      <form id="filters">${filters(list, f)}</form></div>` : ""}
    <section id="results" aria-label="Problems">${results(list, f)}</section>
  </div>
  ${closedList(site)}
  <div class="wrap block"><h2>Know a good problem?</h2>
    <p class="lede"><a href="${esc(newIssue(site, "problem"))}">Propose it</a>. Plain words are enough, and its page will name you.</p></div>` };
}
