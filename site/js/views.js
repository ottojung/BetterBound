// The front page, one page per problem, one per submission.
import { num, plain, short, pointWord, percent } from "./num.js";
import { esc, code, day, time, person, madeBy, withAgent } from "./text.js";
import { scheme } from "./paint.js";
import { long } from "./long.js";
import { handoff } from "./agents.js";
import { entries, rows, address, FEW, noProof } from "./catalog.js";
import { tape } from "./tape.js";
import { meter } from "./meter.js";
import { steps } from "./steps.js";
import { board, first, holder, won, SHOWN, MORE } from "./board.js";
import { tryIt } from "./tryit.js";
import { file, to, toProblem, toSubmission } from "./address.js";

const examples = (w) => w.examples.map(([a, b]) =>
  `<span class="ex"><code>${esc(a)}</code><i aria-label="becomes">→</i><code>${esc(b)}</code></span>`).join("");

// The big number on a page gets smaller type as it gets longer.
const size = (number) => { const n = plain(number).length; return n > 9 ? ' class="longer"' : n > 5 ? ' class="long"' : ""; };

// The newest records of all problems, as news. Nobody is ranked here.
function latest(newest) {
  if (!newest.length) return "";
  return `<section class="wrap block"><h2>Newest records</h2><ol class="news">${newest.map((s) => `<li>
    ${time(s.recordedAt)}<p>${person(s.account)} took <a href="${toSubmission(s.problem.id, s.id)}">${esc(s.problem.title)}</a> from ${num(s.recordBefore)} to ${num(s.recordAfter)} steps${withAgent(s) ? `, ${withAgent(s)}` : ""}</p>
    <b>+${num(s.points)}<small>${percent(s.recordBefore, s.recordAfter)} lower</small></b></li>`).join("")}</ol></section>`;
}

// Two of the ideas on the drawing above, each on one problem.
export const KINDS = [["A cleverer algorithm", "sort-bytes"], ["A new theorem", "goldbach"]];

// `examples` are the boards of the problems in KINDS, or null for one that is not there.
export function home(site, examples) {
  const { problems, open, topics, rows: few, newest } = site.front, many = problems > FEW, n = problems.toLocaleString("en-US");
  const kinds = KINDS.map(([title], i) => {
    const b = examples[i];
    return b && !b.closed ? `<article class="kind"><h3>${title}</h3>
      <div class="case"><h4><a href="${toProblem(b.problem.id)}">${esc(b.problem.title)}</a></h4><p>${esc(b.words.hint)}</p>
      ${tape(b.problem, b.ledger, { size: "mini" })}</div></article>` : "";
  }).join("");
  return { title: "", html: `
  <section class="band hero"><div class="wrap">
    <h1>Find a faster algorithm <span>and set the record.</span></h1>
    <p class="intro">An open record book for algorithms: the fewest steps proved here so far, on ${n} problems from sorting a list to Goldbach's conjecture.${open ? ` <b>${open.toLocaleString("en-US")} ${open === 1 ? "is" : "are"} still unbeaten.</b>` : ""}</p>
    ${meter()}
  </div></section>
  <section class="wrap block"><div class="lead"><h2>${many ? `${n} problems` : "The problems"}</h2>
    <p>Change a program and run it on the problem's page.</p></div>
    ${many ? `<nav class="topics" aria-label="Topics">${topics.slice(0, 12).map(([t, k]) =>
      `<a href="${esc(address({ topic: t }))}">${esc(t)} <small>${k.toLocaleString("en-US")}</small></a>`).join("")}</nav>` : ""}
    ${rows(entries(few))}
    ${many ? `<p class="acts"><a class="btn" href="${to("problems")}">See all ${n} problems</a></p>` : ""}</section>
  <section class="wrap block"><h2>Ways to beat a record</h2><div class="cols two kinds-of">${kinds}</div></section>
  <section class="band inset"><div class="wrap beside"><div><h2>Let your AI agent try</h2>
    <p class="intro">Paste this line into it. It writes a program, checks it and sends it in from your GitHub account.</p></div>
    ${handoff(site)}</div></section>
  ${latest(newest)}` };
}

export function missing(what) {
  return { title: "Not found", html: `<section class="band"><div class="wrap"><h1>No such ${what}</h1>
    <p class="intro">The link may be old or mistyped.</p><p class="acts"><a class="btn" href="${to("problems")}">See all problems</a></p></div></section>` };
}

function history(p, l) {
  const row = (s) => `<tr>
    <td><a href="${toSubmission(p.id, s.id)}">${esc(s.id)}</a><small>${time(s.recordedAt)}</small></td>
    <td>${person(s.account)}${withAgent(s) ? `<small>${withAgent(s)}</small>` : ""}</td>
    <td class="n wide">${won(s) ? `${num(s.recordBefore)} → ${num(s.recordAfter)}` : s === first(l) ? `starts at ${num(s.bound)}` : `proved ${num(s.bound)}, record stays`}</td>
    <td class="n pts">${num(s.points)}${won(s) ? `<small>${percent(s.recordBefore, s.recordAfter)} lower</small>` : ""}</td></tr>`;
  const { html, more } = long([...l.submissions].reverse(), row, SHOWN, MORE);
  return `<div class="listing"><table class="log"><thead><tr><th>Submission</th><th>Account</th><th class="n wide">Record</th><th class="n">Points</th></tr></thead>
    <tbody>${html}</tbody></table>${more}</div>`;
}

// The exact statement. A closed problem is defined in the version that was the last to have it.
function exact(gh, p, w, version) {
  return `<section class="full exact"><details><summary><h2>The exact problem</h2></summary>
      <p>${esc(p.summary)}</p>
      ${w.rules.map((r) => `<p><b>${esc(r.name)}.</b> ${esc(r.text)}</p>`).join("")}
      <p class="aside">Programs of up to ${p.maxSize.toLocaleString("en-US")} words. Defined in Lean as <a href="${gh(`blob/${version}/${p.module.replaceAll(".", "/")}.lean`)}"><code>${esc(p.problemConst)}</code></a>. Proposed by ${person(w.by)}.</p>
    </details></section>`;
}

const fell = (p, l, king) => (l.submissions.length
  ? `<section class="full"><h2>${king ? "How the record fell" : "Submissions"}</h2>${king ? steps(p, l) : ""}${history(p, l)}</section>` : "");

// A problem that had a mistake: its board stays, and takes nothing new.
function closed(gh, { problem: p, words: w, ledger: l, closed: { closedAt, why, next, nextTitle, commit } }) {
  const king = holder(l);
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="${to("problems")}">Problems</a> / Closed</p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(w.plain)}</p><div class="exs">${examples(w)}</div></div>
      <div class="record">${l.record === null ? "" : `<strong${size(l.record)}>${num(l.record)}</strong><span>average steps, the last record</span>`}${king ? `<span class="by">Held by ${person(king.account)} since ${time(king.recordedAt)}${withAgent(king) ? ` <span>${withAgent(king)}</span>` : ""}</span>` : ""}</div></div>
    ${tape(p, l, { flag: false, ends: Boolean(king) })}
    <p class="story"><b>This board closed on ${day(closedAt)}.</b> ${esc(why)} Its records and points stay.${next ? ` It goes on as <a href="${toProblem(next)}">${esc(nextTitle)}</a>.` : ""} <a href="${to("rules")}">The rules</a></p>
  </div></section>
  <div class="wrap page">
    ${king ? `<section class="full"><h2>Leaderboard</h2>${board(l)}</section>` : ""}
    ${fell(p, l, king)}
    ${exact(gh, p, w, esc(commit))}
  </div>` };
}

// `b` is a board, or null if there is no such problem, and `entry` its file in site/inputs.
export function problem(site, gh, b, entry) {
  if (!b) return missing("problem");
  if (b.closed) return closed(gh, b);
  const { problem: p, words: w, ledger: l } = b, king = holder(l);
  const by = king ? `Held by ${person(king.account)} since ${time(king.recordedAt)}${withAgent(king) ? ` <span>${withAgent(king)}</span>` : ""}`
    : l.record === null ? "The first program that is proved right sets it" : "Set by the starting program";
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="${to("problems")}">Problems</a> / <a href="${esc(address({ topic: w.topic }))}">${esc(w.topic)}</a></p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(w.plain)}</p><div class="exs">${examples(w)}</div></div>
      <div class="record">${l.record === null ? `<strong>Open</strong><span>no record yet</span>` : `<strong${size(l.record)}>${num(l.record)}</strong><span>average steps to beat</span>`}<span class="by">${by}</span></div></div>
    ${tape(p, l, { flag: false, ends: Boolean(king) })}
    <p class="story">${noProof(p) ? `<b>No proof needed.</b> You write the program, and Lean runs it on all ${p.inputsRun} possible inputs.`
      : `To ${l.record === null ? "set" : "beat"} it, send a program and a Lean proof of its average.`} <a href="${to("submit", { problem: p.id })}">How to send it</a></p>
  </div></section>
  <div class="wrap page">
    <div class="main">
      <section><h2>Leaderboard</h2>${board(l)}</section>
      <dl class="about-it"><div><dt>Inputs</dt><dd>${esc(w.likely)}</dd></div>
        ${first(l) && w.start ? `<div><dt>Starting program</dt><dd>${esc(w.start)}</dd></div>` : ""}
        <div><dt>Hint</dt><dd><details><summary>Where to look for steps</summary><p>${esc(w.hint)}</p></details></dd></div></dl>
      ${tryIt(p, l, king, entry)}
    </div>
    <aside class="facts">
      ${handoff(site, p)}
      <a class="btn quiet" href="${to("submit", { problem: p.id })}">Do it yourself</a></aside>
    ${fell(p, l, king)}
    ${exact(gh, p, w, "main")}
  </div>` };
}

// A program's code, and a link that saves it as a file.
function source(text, name) {
  return `<section class="full scheme"><h2>The program</h2>
    <p class="acts"><a class="btn quiet" href="data:text/plain;charset=utf-8,${encodeURIComponent(text)}" download="${esc(name)}">Download ${esc(name)}</a></p>
    <details><summary>View the code</summary><div>${code(text, scheme)}</div></details></section>`;
}

// `b` is a board with one of its submissions, or null if there is no such submission.
export function submission(gh, b) {
  if (!b) return missing("submission");
  const { problem: p, ledger: l, submission: s } = b, pid = p.id, sid = s.id;
  const v = s.verdict || {}, file = (name) => gh(`blob/data/submissions/${pid}/${sid}/${name}`), lower = won(s);
  const starts = first(l)?.id === sid;
  const then = { ...l, record: s.recordAfter, submissions: l.submissions.slice(0, l.submissions.findIndex((x) => x.id === sid) + 1) };
  const row = (k, val) => `<div><dt>${k}</dt><dd>${val}</dd></div>`;
  return { title: `${sid}, ${p.title}`, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="${to("problems")}">Problems</a> / <a href="${toProblem(pid)}">${esc(p.title)}</a> / ${esc(sid)}</p>
    <div class="split"><div><h1>${lower ? `${num(s.recordBefore)} down to ${num(s.recordAfter)}` : starts ? `The board started at ${num(s.bound)}` : `Proved ${num(s.bound)}, record stays`}</h1>
      ${lower ? "" : starts ? `<p class="intro">The first program that is proved right sets the record, and earns no points.</p>` : `<p class="intro">The record was already ${num(s.recordBefore)}, so this earned no points.</p>`}
      <p class="by">${person(s.account)} on ${time(s.recordedAt)}${withAgent(s) ? ` <span>${withAgent(s)}</span>` : ""}</p></div>
      <div class="record"><strong${size(s.points)}>${num(s.points)}</strong><span>${pointWord(s.points)} earned</span>${lower ? `<span>The record got ${percent(s.recordBefore, s.recordAfter)} lower</span>` : ""}</div></div>
    ${tape(p, then, { focus: lower ? s.id : null, link: false, flag: false })}
  </div></section>
  <div class="wrap block">${source(s.program, `${pid}-${sid}.scm`)}
    <h2>Details</h2><dl class="rows">
      ${madeBy(s) ? row("Made with", madeBy(s)) : ""}
      ${short(s.bound).exact ? "" : row("Exact average", `${esc(s.bound)}<small>What was proved, ${plain(s.bound)} steps</small>`)}
      ${row("As it was sent", `<a href="${file("program.scm")}">program.scm</a> and <a href="${file("proof.lean")}">proof.lean</a>${noProof(p) ? `<small>Lean ran the program on all ${p.inputsRun} inputs.</small>` : ""}`)}
      ${row("Pull request", `<a href="${gh(`pull/${encodeURIComponent(s.pr)}`)}">#${esc(s.pr)}</a>`)}
      ${row("Checked by", `${(v.checkers || []).map(esc).join(" and ") || "Lean's kernel"}<small><a href="${gh(`blob/data/submissions/${pid}/${sid}/verdict.json`)}">The full verdict</a>${s.signed ? `, <a href="${gh(`blob/data/submissions/${pid}/${sid}/signature.json`)}">GitHub's signature on it</a>` : ""} and <a href="${gh("blob/main/scripts/reproduce.sh")}">a script that repeats the check</a></small>`)}</dl></div>` };
}
