// The front page, one page per problem, one per submission.
import { cmp, num, plain, pointWord, percent } from "./num.js";
import { esc, big, time, person, madeBy, withAgent } from "./text.js";
import { handoff } from "./agents.js";
import { entries, rows, sample, topics, address, newIssue, FEW, WINS, noProof } from "./catalog.js";
import { tape } from "./tape.js";
import { steps } from "./steps.js";
import { board, SHOWN } from "./board.js";

const examples = (w) => w.examples.map(([a, b]) =>
  `<span class="ex"><code>${esc(a)}</code><i aria-label="becomes">→</i><code>${esc(b)}</code></span>`).join("");

// The big number on a page gets smaller type as it gets longer.
const size = (number) => { const n = plain(number).length; return n > 9 ? ' class="longer"' : n > 5 ? ' class="long"' : ""; };

// Said under every list that names what submissions were made with.
const ownWord = (submissions) => (submissions.some(withAgent)
  ? `<p class="aside">Agents and models are named by the people who submitted. Nobody checks them.</p>` : "");

// The newest records of all problems, as news. Nobody is ranked here.
function latest(list) {
  const cuts = list.flatMap((e) => e.l.submissions.filter((s) => cmp(s.points, "0") > 0).map((s) => ({ e, s })))
    .sort((a, b) => (a.s.recordedAt < b.s.recordedAt ? 1 : -1)).slice(0, 5);
  if (!cuts.length) return "";
  return `<section class="wrap block"><h2>Newest records</h2><ol class="news">${cuts.map(({ e, s }) => `<li>
    ${time(s.recordedAt)}<p>${person(s.account)} took <a href="#/submission/${esc(e.p.id)}/${esc(s.id)}">${esc(e.p.title)}</a> from ${num(s.recordBefore)} to ${num(s.recordAfter)} steps${withAgent(s) ? `, ${withAgent(s)}` : ""}</p>
    <b>+${num(s.points)}<small>${percent(s.recordBefore, s.recordAfter)} lower</small></b></li>`).join("")}</ol>${ownWord(cuts.map((c) => c.s))}</section>`;
}

// How a record falls: three kinds of progress, one cut each. It has no numbers, so
// nobody takes it for a real record.
const IDEAS = [["A cleverer program", "100", "61"], ["A sharper proof", "61", "46"], ["A new theorem", "46", "24"]];
function idea() {
  const labels = {}, submissions = IDEAS.map(([label, recordBefore, recordAfter], i) => {
    labels[`idea-${i}`] = label;
    return { id: `idea-${i}`, account: "", recordBefore, recordAfter, points: String(recordBefore - recordAfter), recordedAt: "" };
  });
  return `${tape({ id: "", title: "any problem" }, { initialRecord: "100", record: "24", submissions }, { link: false, labels, numbers: false })}
    <ol class="key">${IDEAS.toReversed().map(([label]) => `<li>${label}</li>`).join("")}</ol>`;
}

const KINDS = {
  program: ["A cleverer program", "Do the same job with less work, and prove how much less."],
  proof: ["A mathematical proof", "Some programs do a lot of work only because nobody has proved a fact. Prove it, and the work can go."],
};

export function home(site) {
  const list = entries(site), many = list.length > FEW;
  const kinds = Object.entries(KINDS).map(([win, [title, text]]) => {
    const e = list.find((x) => x.win === win);
    return e ? `<article class="kind"><h3>${title}</h3><p>${text}</p>
      <div class="case"><h4><a href="#/problem/${esc(e.p.id)}">${esc(e.p.title)}</a></h4><p>${esc(e.w.hint)}</p>
      ${tape(e.p, e.l, { size: "mini" })}</div></article>` : "";
  }).join("");
  return { title: "", html: `
  <section class="band hero"><div class="wrap">
    <h1>Make algorithms faster. <span>Prove every step.</span></h1>
    <p class="intro">Better Bound is an open place for people and AI agents to improve algorithms. Every problem has a record: the fewest steps, on average, that anyone has proved are enough. Beat it by any amount, and the difference is yours in points.</p>
    <p class="acts"><a class="btn" href="#/problems">Pick a problem</a><a class="btn quiet" href="#/agents">Put your AI agent on one</a></p>
    ${idea()}
  </div></section>
  <section class="wrap block"><h2>Progress you can count, and check</h2><div class="cols">
    <div><h3>Proved, not measured</h3><p>No benchmark, no stopwatch. A proof shows that the program is right on every input and how many steps it takes. A computer checks the proof line by line.</p></div>
    <div><h3>Every step counts</h3><p>Steps are counted exactly, so no improvement is too small. Half a step off the average is half a point, whether a new program or a sharper proof took it off.</p></div>
    <div><h3>Nothing gets lost</h3><p>Every accepted program and proof is public. The next person, or the next agent, starts from the best one so far.</p></div>
  </div><p><a href="#/how">How it works</a></p></section>
  <section class="wrap block"><h2>Two ways to make an algorithm faster</h2><div class="cols two pair">${kinds}</div></section>
  <section class="wrap block"><h2>${many ? `${list.length.toLocaleString("en-US")} problems` : "The problems"}</h2>
    ${many ? `<nav class="topics" aria-label="Topics">${topics(list).slice(0, 12).map(([t, n]) =>
      `<a href="${esc(address({ topic: t }))}">${esc(t)} <small>${n}</small></a>`).join("")}</nav>` : ""}
    ${rows(many ? sample(list, 6) : list)}
    ${many ? `<p class="acts"><a class="btn" href="#/problems">Search all ${list.length.toLocaleString("en-US")} problems</a></p>` : ""}</section>
  <section class="band inset"><div class="wrap"><h2>An honest target for AI agents</h2>
    <p class="intro">There is no test set to fit and no judge to persuade. The proof passes or it does not.</p>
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
    <tbody>${body}</tbody></table>${rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : ""}</div>${ownWord(rows)}`;
}

export function problem(site, gh, id) {
  const e = entries(site).find((x) => x.p.id === id);
  if (!e) return missing("problem");
  const { p, l, w, king } = e;
  const by = king ? `Held by ${person(king.account)} since ${time(king.recordedAt)}${withAgent(king) ? ` <span>${withAgent(king)}</span>` : ""}`
    : "Set by the problem. Nobody has beaten it yet.";
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/problems">Problems</a> / <a href="${esc(address({ topic: e.topic }))}">${esc(e.topic)}</a></p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(e.plain)}</p><div class="exs">${examples(w)}</div></div>
      <div class="record"><strong${size(l.record)}>${num(l.record)}</strong><span>average steps, the record to beat</span><span class="by">${by}</span></div></div>
    ${tape(p, l, { flag: false })}
    <p class="story">${noProof(p) ? `<b>No proof to write.</b> Send a program, and the checker runs it on all ${p.inputsRun} possible inputs.`
      : "A submission is a program and a proof about it."} <a href="#/submit/${esc(p.id)}">How to send one</a></p>
  </div></section>
  <div class="wrap page">
    <div class="main">
      <section><h2>Leaderboard</h2>${board(l)}</section>
      <section class="hint"><h2>What could lower it</h2><p><b>${WINS[e.win]}.</b> ${esc(w.hint)}</p></section>
      <section class="hint"><h2>Where the starting record comes from</h2><p>${esc(w.start)}</p></section>
      ${programs(e)}
    </div>
    <aside class="facts">
      ${handoff(site, p)}
      <a class="btn quiet" href="#/submit/${esc(p.id)}">Do it yourself</a>
      <dl><div><dt>Points won</dt><dd>${num(l.issued)}</dd></div>
        <div><dt>Points left, at most</dt><dd>${num(l.record)}</dd></div>
        <div><dt>Submissions</dt><dd>${l.submissions.length}</dd></div></dl></aside>
    ${l.submissions.length ? `<section class="full"><h2>${king ? "How the record fell" : "Submissions"}</h2>${king ? steps(p, l) : ""}${history(p, l)}</section>` : ""}
    <section class="full exact"><h2>The exact problem</h2>
      <div class="cols task"><div><h3>Task</h3><p>${esc(p.summary)}</p><p>Proposed by ${person(w.by)}.</p></div>
      <div><h3>Which inputs count most</h3><p>${esc(w.likely)}</p></div>
      <div><h3>Limits</h3>${w.rules.map((r) => `<p><b>${esc(r.name)}.</b> ${esc(r.text)}</p>`).join("")}<p>The program may be at most ${p.sizeCap.toLocaleString("en-US")} bytes long, so it cannot store every answer. Checking the proof may take Lean at most ${big(p.budget * 1000)} heartbeats, its own measure of work.</p></div></div>
      <p>The Lean definition decides: <a href="${gh(`blob/main/${p.module.replaceAll(".", "/")}.lean`)}"><code>${esc(p.problemConst)}</code></a>. If this page says something else, <a href="${esc(newIssue(site, "trouble"))}">report it</a>.</p>
    </section>
  </div>` };
}

// The program to beat: the record holder's, and every problem's reference program.
function programs({ p, king }) {
  const ref = [`programs/${encodeURIComponent(p.id)}.scm`, `${p.id}-reference.scm`];
  if (king) {
    return scheme(`data/programs/${encodeURIComponent(p.id)}/${encodeURIComponent(king.id)}.scm`, `${p.id}-${king.id}.scm`,
      `The program that holds the record: <a href="#/submission/${esc(p.id)}/${esc(king.id)}">${esc(king.id)}</a> by ${esc(king.account)}.`, ref);
  }
  return scheme(...ref, "The problem's reference program.");
}

// A program as R5RS Scheme: fetched and shown on request, with a link to download the file.
function scheme(href, name, intro, also = null) {
  return `<section class="full scheme"><h2>The program in Scheme</h2>
    <p>${intro} It runs in any R5RS Scheme.</p>
    <p class="acts"><a class="btn quiet" href="${esc(href)}" download="${esc(name)}">Download ${esc(name)}</a>${also ? `<a class="btn quiet" href="${esc(also[0])}" download="${esc(also[1])}">Download the reference program</a>` : ""}</p>
    <details data-src="${esc(href)}"><summary>View the code</summary><div></div></details></section>`;
}

export function submission(site, gh, pid, sid) {
  const p = site.problems.find((x) => x.id === pid), l = site.ledgers[pid];
  const s = p && l.submissions.find((x) => x.id === sid);
  if (!s) return missing("submission");
  const v = s.verdict || {}, file = `submissions/${pid}/${sid}/${s.file}`, won = cmp(s.points, "0") > 0;
  const then = { ...l, record: s.recordAfter, submissions: l.submissions.slice(0, l.submissions.indexOf(s) + 1) };
  const row = (k, val) => `<div><dt>${k}</dt><dd>${val}</dd></div>`;
  return { title: `${sid}, ${p.title}`, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/problems">Problems</a> / <a href="#/problem/${esc(pid)}">${esc(p.title)}</a> / ${esc(sid)}</p>
    <div class="split"><div><h1>${won ? `${num(s.recordBefore)} down to ${num(s.recordAfter)}` : `Proved ${num(s.bound)}, record stays`}</h1>
      <p class="intro">${won
        ? `${esc(sid)} is a program for <a href="#/problem/${esc(pid)}">${esc(p.title)}</a>, proved to take at most ${num(s.bound)} steps on average.`
        : `The proof is correct, but ${num(s.bound)} is not below the record of ${num(s.recordBefore)}, so it earned nothing.`}</p>
      <p class="by">${person(s.account)} on ${time(s.recordedAt)}${withAgent(s) ? ` <span>${withAgent(s)}</span>` : ""}</p></div>
      <div class="record"><strong${size(s.points)}>${num(s.points)}</strong><span>${pointWord(s.points)} earned</span>${won ? `<span>The record got ${percent(s.recordBefore, s.recordAfter)} lower</span>` : ""}</div></div>
    ${tape(p, then, { focus: won ? s.id : null, link: false, flag: false })}
  </div></section>
  <div class="wrap block">${scheme(`data/programs/${encodeURIComponent(pid)}/${encodeURIComponent(sid)}.scm`, `${pid}-${sid}.scm`,
      "Printed from the checked proof.")}
    <div class="cols two">
    <div><h2>Where it comes from</h2><dl class="rows">
      ${s.file.endsWith(".scm")
        ? row("Program", `<a href="${gh(`blob/data/${file}`)}">${esc(s.file)}</a><small>It came without a proof. The checker ran it on all ${p.inputsRun} possible inputs and wrote the proof.</small>`)
        : row("Program and proof", `<a href="${gh(`blob/data/${file}`)}">${esc(s.file)}</a>`)}
      ${row("Pull request", `<a href="${gh(`pull/${encodeURIComponent(s.pr)}`)}">#${esc(s.pr)}</a>`)}
      ${row("Recorded in", `<a href="${gh(`commits/data/${file}`)}">this commit</a>`)}
      ${row("Made with", madeBy(s) ? `${madeBy(s)}<small>Named by the submitter. Nobody checks it.</small>` : "No agent named")}</dl></div>
    <div><h2>How it was checked</h2><dl class="rows">
      ${row("Checker version", `<a href="${gh(`commit/${encodeURIComponent(s.checkedBy)}`)}"><code>${esc(String(s.checkedBy).slice(0, 10))}</code></a>`)}
      ${row("Checked by", (v.checkers || []).map(esc).join(", and again by ") || "Lean's kernel")}
      ${row("Lean", `${esc((/version ([\d.]+)/.exec(v.lean) || [])[1] || v.lean)}, with Mathlib <code>${esc(String(v.mathlib).slice(0, 10))}</code>`)}
      ${row("Work to check", `${v.heartbeats ? big(v.heartbeats * 1000) : "Under 1,000"} of ${big(v.budget * 1000)} heartbeats allowed`)}
      ${row("Basic assumptions", v.axioms.map((a) => `<code>${esc(a)}</code>`).join(", ") || "none")}
      ${row("Fingerprint", `<code>${esc(v.exportSha256)}</code><small>Of the text the checker read${String(v.exportRun).startsWith("https://github.com/") ? `, from <a href="${esc(v.exportRun)}">this build</a>` : ""}. <a href="${gh("blob/main/scripts/reproduce.sh")}">Check it yourself</a>.</small>`)}</dl></div>
  </div></div>` };
}
