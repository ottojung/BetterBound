// The front page, one page per problem, one per submission.
import { cmp, num, plain, short, pointWord, percent } from "./num.js";
import { esc, day, time, person, madeBy, withAgent } from "./text.js";
import { handoff } from "./agents.js";
import { entries, rows, sample, topics, address, FEW, noProof } from "./catalog.js";
import { tape } from "./tape.js";
import { meter } from "./meter.js";
import { steps } from "./steps.js";
import { board, first, holder, SHOWN } from "./board.js";
import { tryIt } from "./tryit.js";
import { early } from "./rules.js";

const examples = (w) => w.examples.map(([a, b]) =>
  `<span class="ex"><code>${esc(a)}</code><i aria-label="becomes">→</i><code>${esc(b)}</code></span>`).join("");

// The big number on a page gets smaller type as it gets longer.
const size = (number) => { const n = plain(number).length; return n > 9 ? ' class="longer"' : n > 5 ? ' class="long"' : ""; };

// The newest records of all problems, as news. Nobody is ranked here.
function latest(list) {
  const cuts = list.flatMap((e) => e.l.submissions.filter((s) => cmp(s.points, "0") > 0).map((s) => ({ e, s })))
    .sort((a, b) => (a.s.recordedAt < b.s.recordedAt ? 1 : -1)).slice(0, 5);
  if (!cuts.length) return "";
  return `<section class="wrap block"><h2>Newest records</h2><ol class="news">${cuts.map(({ e, s }) => `<li>
    ${time(s.recordedAt)}<p>${person(s.account)} took <a href="#/submission/${esc(e.p.id)}/${esc(s.id)}">${esc(e.p.title)}</a> from ${num(s.recordBefore)} to ${num(s.recordAfter)} steps${withAgent(s) ? `, ${withAgent(s)}` : ""}</p>
    <b>+${num(s.points)}<small>${percent(s.recordBefore, s.recordAfter)} lower</small></b></li>`).join("")}</ol></section>`;
}

// Two of the ideas on the drawing above, each on one problem.
const KINDS = [["A cleverer algorithm", "sort-bytes"], ["A new theorem", "goldbach"]];

export function home(site) {
  const list = entries(site), many = list.length > FEW, open = list.filter((e) => e.state === "start").length;
  const n = list.length.toLocaleString("en-US"), easy = list.filter((e) => noProof(e.p)).length;
  const kinds = KINDS.map(([title, id]) => {
    const e = list.find((x) => x.p.id === id);
    return e ? `<article class="kind"><h3>${title}</h3>
      <div class="case"><h4><a href="#/problem/${esc(e.p.id)}">${esc(e.p.title)}</a></h4><p>${esc(e.w.hint)}</p>
      ${tape(e.p, e.l, { size: "mini" })}</div></article>` : "";
  }).join("");
  return { title: "", html: `
  <section class="band hero"><div class="wrap">
    <h1>Find a faster algorithm <span>and set the record.</span></h1>
    <p class="intro">Better Bound is an open record book for algorithms. A record is the fewest steps that anyone has needed to solve a problem. There are ${n}, from sorting a list to Goldbach's conjecture${open ? `, and <b>${open.toLocaleString("en-US")} still ${open === 1 ? "stands" : "stand"} where ${open === 1 ? "it" : "they"} started</b>` : ""}.</p>
    <p class="acts"><a class="btn" href="#/problems">Pick a problem</a><a class="btn quiet" href="#/agents">Send your AI agent</a></p>
    ${early(site)}
    ${meter()}
  </div></section>
  <section class="wrap block"><h2>Ways to beat a record</h2><div class="cols two kinds-of">${kinds}</div>
    <p>A step is one small operation, such as reading a value or adding two numbers. Every step you take off is a point, and the record carries your name until somebody beats it. <a href="#/how">How it works</a></p></section>
  <section class="wrap block"><h2>${many ? `${n} problems` : "The problems"}</h2>
    <p class="lede">Each one has a working program to begin with. Change it, run it on the page and see how many steps you saved.${easy ? ` For <a href="${esc(address({ proof: "none" }))}">${easy} small ones</a> that is all you need. The others also need a proof in Lean.` : ""}</p>
    ${many ? `<nav class="topics" aria-label="Topics">${topics(list).slice(0, 12).map(([t, k]) =>
      `<a href="${esc(address({ topic: t }))}">${esc(t)} <small>${k}</small></a>`).join("")}</nav>` : ""}
    ${rows(many ? sample(list, 6) : list)}
    ${many ? `<p class="acts"><a class="btn" href="#/problems">See all ${n} problems</a></p>` : ""}</section>
  <section class="band inset"><div class="wrap"><h2>Let your AI agent try</h2>
    <p class="intro">Paste this line into it. It reads the task, writes a program, checks it on your computer and sends it in from your GitHub account.</p>
    ${handoff(site)}</div></section>
  ${latest(list)}` };
}

function missing(what) {
  return { title: "Not found", html: `<section class="band"><div class="wrap"><h1>No such ${what}</h1>
    <p class="intro">The link may be old or mistyped.</p><p class="acts"><a class="btn" href="#/problems">See all problems</a></p></div></section>` };
}

function history(p, l) {
  const rows = [...l.submissions].reverse();
  const body = rows.map((s, i) => `<tr${i >= SHOWN ? " data-extra hidden" : ""}>
    <td><a href="#/submission/${esc(p.id)}/${esc(s.id)}">${esc(s.id)}</a><small>${time(s.recordedAt)}</small></td>
    <td>${person(s.account)}${withAgent(s) ? `<small>${withAgent(s)}</small>` : ""}</td>
    <td class="n wide">${num(s.bound)}</td>
    <td class="n wide">${cmp(s.points, "0") > 0 ? `${num(s.recordBefore)} → ${num(s.recordAfter)}` : `stays ${num(s.recordAfter)}`}</td>
    <td class="n pts">${num(s.points)}${cmp(s.points, "0") > 0 ? `<small>${percent(s.recordBefore, s.recordAfter)} lower</small>` : ""}</td></tr>`).join("");
  return `<div class="listing"><table class="log"><thead><tr><th>Submission</th><th>Account</th><th class="n wide">Proved</th><th class="n wide">Record</th><th class="n">Points</th></tr></thead>
    <tbody>${body}</tbody></table>${rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : ""}</div>`;
}

// The exact statement. A closed problem is defined in the version that was the last to have it.
function exact(gh, p, w, version) {
  return `<section class="full exact"><h2>The exact problem</h2>
      <p>${esc(p.summary)}</p>
      ${w.rules.map((r) => `<p><b>${esc(r.name)}.</b> ${esc(r.text)}</p>`).join("")}
      <p class="aside">Programs of up to ${p.maxSize.toLocaleString("en-US")} words. Defined in Lean as <a href="${gh(`blob/${version}/${p.module.replaceAll(".", "/")}.lean`)}"><code>${esc(p.problemConst)}</code></a>. Proposed by ${person(w.by)}.</p>
    </section>`;
}

const fell = (p, l, king) => (l.submissions.length
  ? `<section class="full"><h2>${king ? "How the record fell" : "Submissions"}</h2>${king ? steps(p, l) : ""}${history(p, l)}</section>` : "");

// A problem that had a mistake: its board stays, and takes nothing new.
function closed(site, gh, { problem: p, words: w, closedAt, why, next, commit }) {
  const l = site.ledgers[p.id], king = holder(l), after = site.problems.find((x) => x.id === next) || site.closed.find((c) => c.id === next)?.problem;
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/problems">Problems</a> / Closed</p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(w.plain)}</p><div class="exs">${examples(w)}</div></div>
      <div class="record">${l.record === null ? "" : `<strong${size(l.record)}>${num(l.record)}</strong><span>average steps, the last record</span>`}${king ? `<span class="by">Held by ${person(king.account)} since ${time(king.recordedAt)}${withAgent(king) ? ` <span>${withAgent(king)}</span>` : ""}</span>` : ""}</div></div>
    ${tape(p, l, { flag: false, ends: Boolean(king) })}
    <p class="story"><b>This board closed on ${day(closedAt)}.</b> ${esc(why)} Its records and points stay.${after ? ` It goes on as <a href="#/problem/${esc(after.id)}">${esc(after.title)}</a>.` : ""} <a href="#/rules">The rules</a></p>
  </div></section>
  <div class="wrap page">
    ${king ? `<section class="full"><h2>Leaderboard</h2>${board(l)}</section>` : ""}
    ${fell(p, l, king)}
    ${exact(gh, p, w, esc(commit))}
  </div>` };
}

export function problem(site, gh, id) {
  const e = entries(site).find((x) => x.p.id === id), old = site.closed.find((c) => c.id === id);
  if (old) return closed(site, gh, old);
  if (!e) return missing("problem");
  const { p, l, w, king } = e;
  const by = king ? `Held by ${person(king.account)} since ${time(king.recordedAt)}${withAgent(king) ? ` <span>${withAgent(king)}</span>` : ""}`
    : l.record === null ? "The first program that is proved right sets it" : "Set by the starting program";
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/problems">Problems</a> / <a href="${esc(address({ topic: e.topic }))}">${esc(e.topic)}</a></p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(e.plain)}</p><div class="exs">${examples(w)}</div></div>
      <div class="record">${l.record === null ? `<strong>Open</strong><span>no record yet</span>` : `<strong${size(l.record)}>${num(l.record)}</strong><span>average steps, the record to beat</span>`}<span class="by">${by}</span></div></div>
    ${tape(p, l, { flag: false, ends: Boolean(king) })}
    <p class="story">${noProof(p) ? `<b>No proof needed.</b> You write the program, and Lean runs it on all ${p.inputsRun} possible inputs.`
      : `To ${l.record === null ? "set" : "beat"} it, send a program and a Lean proof of its average.`} <a href="#/submit/${esc(p.id)}">How to send it</a></p>
  </div></section>
  <div class="wrap page">
    <div class="main">
      <section><h2>Leaderboard</h2>${board(l)}</section>
      ${first(l) && w.start ? `<section class="hint"><h2>The starting program</h2><p>${esc(w.start)}</p></section>` : ""}
      <section class="hint"><h2>What the inputs look like</h2><p>${esc(w.likely)}</p></section>
      <section class="hint"><h2>Where to look for steps</h2><p>${esc(w.hint)}</p></section>
      ${tryIt(site, gh, e)}
    </div>
    <aside class="facts">
      ${handoff(site, p)}
      <a class="btn quiet" href="#/submit/${esc(p.id)}">Do it yourself</a></aside>
    ${fell(p, l, king)}
    ${exact(gh, p, w, "main")}
  </div>` };
}

// A program's code: fetched and shown on request, with a link to download the file.
function scheme(href, name) {
  return `<section class="full scheme"><h2>The program</h2>
    <p class="acts"><a class="btn quiet" href="${esc(href)}" download="${esc(name)}">Download ${esc(name)}</a></p>
    <details data-src="${esc(href)}"><summary>View the code</summary><div></div></details></section>`;
}

export function submission(site, gh, pid, sid) {
  const p = [...site.problems, ...site.closed.map((c) => c.problem)].find((x) => x.id === pid), l = site.ledgers[pid];
  const s = p && l.submissions.find((x) => x.id === sid);
  if (!s) return missing("submission");
  const v = s.verdict || {}, file = (name) => gh(`blob/data/submissions/${pid}/${sid}/${name}`), won = cmp(s.points, "0") > 0;
  const then = { ...l, record: s.recordAfter, submissions: l.submissions.slice(0, l.submissions.indexOf(s) + 1) };
  const row = (k, val) => `<div><dt>${k}</dt><dd>${val}</dd></div>`;
  return { title: `${sid}, ${p.title}`, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/problems">Problems</a> / <a href="#/problem/${esc(pid)}">${esc(p.title)}</a> / ${esc(sid)}</p>
    <div class="split"><div><h1>${won ? `${num(s.recordBefore)} down to ${num(s.recordAfter)}` : `Proved ${num(s.bound)}, record stays`}</h1>
      ${won ? "" : `<p class="intro">The record was already ${num(s.recordBefore)}, so this earned no points.</p>`}
      <p class="by">${person(s.account)} on ${time(s.recordedAt)}${withAgent(s) ? ` <span>${withAgent(s)}</span>` : ""}</p></div>
      <div class="record"><strong${size(s.points)}>${num(s.points)}</strong><span>${pointWord(s.points)} earned</span>${won ? `<span>The record got ${percent(s.recordBefore, s.recordAfter)} lower</span>` : ""}</div></div>
    ${tape(p, then, { focus: won ? s.id : null, link: false, flag: false })}
  </div></section>
  <div class="wrap block">${scheme(`data/programs/${encodeURIComponent(pid)}/${encodeURIComponent(sid)}.scm`, `${pid}-${sid}.scm`)}
    <h2>Details</h2><dl class="rows">
      ${madeBy(s) ? row("Made with", madeBy(s)) : ""}
      ${short(s.bound).exact ? "" : row("Exact average", `${esc(s.bound)}<small>What was proved, ${plain(s.bound)} steps</small>`)}
      ${row("As it was sent", `<a href="${file("program.scm")}">program.scm</a> and <a href="${file("proof.lean")}">proof.lean</a>${noProof(p) ? `<small>Lean ran the program on all ${p.inputsRun} inputs.</small>` : ""}`)}
      ${row("Pull request", `<a href="${gh(`pull/${encodeURIComponent(s.pr)}`)}">#${esc(s.pr)}</a>`)}
      ${row("Checked by", `${(v.checkers || []).map(esc).join(" and ") || "Lean's kernel"}<small><a href="${gh(`blob/data/submissions/${pid}/${sid}/verdict.json`)}">The full verdict</a>${s.signed ? `, <a href="${gh(`blob/data/submissions/${pid}/${sid}/signature.json`)}">GitHub's signature on it</a>` : ""} and <a href="${gh("blob/main/scripts/reproduce.sh")}">a script that repeats the check</a></small>`)}</dl></div>` };
}
