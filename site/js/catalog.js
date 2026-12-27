// The catalog: every problem as one line, and the ways to narrow the list down.
// The address holds the search and the filters, so a narrowed list can be shared.
import { ratio, num, plain } from "./num.js";
import { esc, day, count } from "./text.js";
import { holder } from "./board.js";

export const WINS = { program: "A cleverer program", proof: "A theorem", both: "Either" };
export const STATES = { open: "No record yet", start: "Not beaten yet", beaten: "Beaten" };
const PROOFS = { none: "Not needed", yours: "Needed" };
const SORTS = { "": "Suggested order", newest: "Newest record", quiet: "Fewest submissions", title: "A to Z" };
const PAGE = 40;    // rows shown before "Show more"
export const FEW = 8; // up to this many problems, a plain list needs no filters

// Whether a kind of progress could help: a problem marked "both" answers to either.
const helps = (e, win) => e.win === win || e.win === "both";

// The forms in .github/ISSUE_TEMPLATE.
export const newIssue = (site, form) => `https://github.com/${site.repository}/issues/new?template=${form}.yml`;

export const words = (site, p) => site.words[p.id];

// A problem with so few inputs that Lean runs a program on all of them, and nobody has to
// write a proof.
export const noProof = (p) => p.inputsRun > 0;

// The short facts under a problem's name; the search finds them too.
const FIRST = "Good first problem";
const kinds = (e) => [e.topic, ...(e.win === "program" ? [] : ["A theorem would help"]), ...e.w.rules.map((r) => r.name), ...(noProof(e.p) ? ["No proof needed"] : []), ...(e.w.first ? [FIRST] : [])];

// What the list needs to know about each problem. The front page's examples come first.
export function entries(site) {
  const all = site.problems.map((p) => {
    const l = site.ledgers[p.id], w = words(site, p), king = holder(l);
    return { p, l, w, king, plain: w.plain, topic: w.topic, win: w.win,
      state: king ? "beaten" : l.record === null ? "open" : "start", proof: noProof(p) ? "none" : "yours" };
  });
  return [...all.filter((e) => e.w.featured), ...all.filter((e) => !e.w.featured)];
}

export function parse(query) {
  const q = new URLSearchParams(query || "");
  return { q: q.get("q") || "", topic: q.get("topic") || "", win: q.get("win") || "", state: q.get("state") || "", proof: q.get("proof") || "", sort: q.get("sort") || "" };
}

export function address(f) {
  const q = new URLSearchParams(Object.entries(f).filter(([, v]) => v));
  return `#/problems${q.size ? `?${q}` : ""}`;
}

export function select(list, f) {
  const terms = f.q.toLowerCase().split(/\s+/).filter(Boolean);
  const out = list.filter((e) => {
    const text = `${e.p.id} ${e.p.title} ${e.plain} ${kinds(e).join(" ")}`.toLowerCase();
    return terms.every((t) => text.includes(t)) && (!f.topic || e.topic === f.topic)
      && (!f.win || helps(e, f.win)) && (!f.state || e.state === f.state)
      && (!f.proof || e.proof === f.proof);
  });
  const newest = (e) => (e.king ? e.king.recordedAt : "");
  if (f.sort === "newest") out.sort((a, b) => (newest(a) < newest(b) ? 1 : newest(a) > newest(b) ? -1 : 0));
  if (f.sort === "quiet") out.sort((a, b) => a.l.submissions.length - b.l.submissions.length);
  if (f.sort === "title") out.sort((a, b) => a.p.title.localeCompare(b.p.title));
  return out;
}

// How much of the starting number is left, as a short piece of the tape.
function gauge(e) {
  if (e.state === "open") return `<div class="gauge"><small>${STATES.open}</small></div>`;
  const left = 100 * ratio(e.l.record, e.l.initialRecord);
  const note = e.state === "beaten" ? `${esc(e.king.account)}, ${day(e.king.recordedAt)}` : STATES[e.state];
  return `<div class="gauge ${e.state}"><span aria-hidden="true"><i style="width:${left}%"></i></span>
    <small>${note}</small></div>`;
}

function row(e, i) {
  return `<li class="row"${i >= PAGE ? " data-extra hidden" : ""}>
    <div class="about"><h3><a href="#/problem/${esc(e.p.id)}">${esc(e.p.title)}</a></h3>
      <p>${esc(e.plain)}</p><p class="kinds">${kinds(e).map((k) => `<span>${esc(k)}</span>`).join("")}</p></div>
    ${gauge(e)}
    <div class="now"><b>${e.state === "open" ? "Open" : num(e.l.record)}</b><small>${e.state === "open" ? "the first program sets it" : e.state === "beaten" ? `down from ${num(e.l.initialRecord)}` : `<span class="unit">average steps</span>`}</small></div></li>`;
}

export function rows(list) {
  return `<div class="listing"><div class="rowhead" aria-hidden="true"><span>Problem</span><span>Compared with the start</span><span>Average steps</span></div>
    <ol class="rows-list">${list.map(row).join("")}</ol>
    ${list.length > PAGE ? `<button type="button" class="btn quiet" data-more="${PAGE}">Show ${PAGE} more</button>` : ""}</div>`;
}

// A few problems that show the range: one of each topic before a second of any.
export function sample(list, n) {
  const seen = new Map(), turn = list.map((e) => { seen.set(e.topic, (seen.get(e.topic) || 0) + 1); return [seen.get(e.topic), e]; });
  return turn.sort((a, b) => a[0] - b[0]).slice(0, n).map(([, e]) => e);
}

export function topics(list) {
  const n = new Map();
  for (const e of list) n.set(e.topic, (n.get(e.topic) || 0) + 1);
  return [...n].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
}

// One group of choices. The numbers say how many problems each choice would show.
function group(list, f, key, legend, choices) {
  const option = (value, label) => {
    const n = select(list, { ...f, [key]: value }).length;
    return `<label${n ? "" : ' class="none-left"'}><input type="radio" name="${key}" value="${esc(value)}"${value ? "" : ' class="all"'} data-filter${f[key] === value ? " checked" : ""}>
      <span>${esc(label)}</span><small>${n.toLocaleString("en-US")}</small></label>`;
  };
  return `<fieldset><legend>${legend}</legend>${option("", "All")}${choices.map(([v, label]) => option(v, label)).join("")}</fieldset>`;
}

export function filters(list, f) {
  const used = (key, names) => Object.entries(names).filter(([k]) => list.some((e) => e[key] === k));
  const wins = Object.entries(WINS).filter(([k]) => k !== "both" && list.some((e) => helps(e, k)));
  return group(list, f, "win", "What would help", wins)
    + group(list, f, "state", "Record", used("state", STATES))
    + group(list, f, "proof", "Proof", used("proof", PROOFS))
    + group(list, f, "topic", "Topic", topics(list).map(([t]) => [t, t]));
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
      <p><a href="#/problem/${esc(c.id)}">${esc(c.problem.title)}</a></p>${site.ledgers[c.id].record === null ? "" : `<b>${num(site.ledgers[c.id].record)}<small>average steps</small></b>`}</li>`).join("")}</ol></div>`;
}

export function catalog(site, query) {
  const list = entries(site), f = parse(query), many = list.length > FEW;
  const sorts = Object.entries(SORTS).map(([v, t]) => `<option value="${v}"${v === f.sort ? " selected" : ""}>${t}</option>`).join("");
  return { title: "Problems", html: `
  <section class="band slim"><div class="wrap"><h1>Problems</h1>
    <p class="intro">Each one starts from a simple program that leaves plenty of room. New here? Take <a href="${esc(address({ q: "good first" }))}">a good first problem</a>, or <a href="${esc(address({ proof: "none" }))}">one that needs no proof</a>.</p>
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
    <p class="lede"><a href="${esc(newIssue(site, "problem"))}">Propose it</a>. Describe the task and the inputs that come up most, in plain words. If it goes up, its page names you.</p></div>` };
}
