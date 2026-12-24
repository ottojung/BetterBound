// The record pages: the front page, one page per problem, one per submission.
import { cmp, num, plain } from "./num.js";
import { esc, big, time, person, code } from "./text.js";
import { tape } from "./tape.js";
import { steps } from "./steps.js";
import { board, podium, holder, SHOWN } from "./board.js";

const examples = (w) => (w.examples || []).map(([a, b]) =>
  `<span class="ex"><code>${esc(a)}</code><i aria-label="becomes">→</i><code>${esc(b)}</code></span>`).join("");

const words = (site, p) => site.words[p.id] || { plain: p.summary };

const isOpen = (p) => !p.closed;

function featured(site) {
  const last = (p) => { const s = holder(site.ledgers[p.id]); return s ? s.recordedAt : ""; };
  return site.problems.filter(isOpen).sort((a, b) => (last(a) < last(b) ? 1 : -1))[0];
}

function closedList(site) {
  const old = site.problems.filter((p) => !isOpen(p));
  if (!old.length) return "";
  const items = old.map((p) => `<li><a href="#/problem/${esc(p.id)}">${esc(p.title)}</a>
    <span>record ${num(site.ledgers[p.id].record)} steps</span></li>`).join("");
  return `<section class="wrap block"><div class="headline"><h2>Closed versions</h2>
    <p>These first versions also took programs written as raw machine instructions. They take no more submissions, and their records stay as they were.</p></div>
    <ul class="closed">${items}</ul></section>`;
}

export function home(site) {
  const f = featured(site), fl = site.ledgers[f.id], king = holder(fl);
  const story = king
    ? `Newest record: <a href="#/problem/${esc(f.id)}">${esc(f.title)}</a>. ${esc(king.account)} cut it from ${num(king.recordBefore)} to ${num(king.recordAfter)} steps and earned ${num(king.points)} points.`
    : `First up: <a href="#/problem/${esc(f.id)}">${esc(f.title)}</a>. The tape is still at full length.`;
  const cards = site.problems.filter(isOpen).map((p) => {
    const l = site.ledgers[p.id], w = words(site, p);
    return `<article class="card">
      <div class="what"><h3><a href="#/problem/${esc(p.id)}">${esc(p.title)}</a></h3>
        <p>${esc(w.plain)}</p><div class="exs">${examples(w)}</div></div>
      ${tape(p, l, { size: "mini" })}
      <div class="lead"><h4>Leaderboard <span>Points</span></h4>${podium(l)}</div>
      <a class="go" href="#/problem/${esc(p.id)}">Full leaderboard and history</a>
    </article>`;
  }).join("");
  return { title: "", html: `
  <section class="band hero"><div class="wrap">
    <h1><span>Make it take fewer steps.</span> <span>Then prove it.</span></h1>
    <p class="intro">Each problem here has a record: the lowest average number of steps that a program is proved to stay within. Prove a lower number and you cut a piece off the tape. The length of that piece is your points.</p>
    <p class="acts"><a class="btn" href="#/submit">Try to beat a record</a><a class="btn quiet" href="#/how">See how it works</a></p>
    ${tape(f, fl)}
    <p class="story">${story}</p>
  </div></section>
  <section class="wrap block"><div class="headline"><h2>Problems</h2>
    <p>Every problem keeps its own leaderboard. A step saved in one problem says nothing about a step in another, so points are never added across problems.</p></div>
    <div class="cards">${cards}</div></section>
  <section class="wrap block three">
    <div><h3>Write a program</h3><p>In a small part of R5RS Scheme, with <code>define</code>, <code>if</code> and loops written as tail recursion. Every operation has a known price in steps.</p></div>
    <div><h3>Prove two things</h3><p>That it gives the right answer on every possible input, and that its average number of steps is at most your number.</p></div>
    <div><h3>Let the checker decide</h3><p>Lean, a proof checker, reads the proof on GitHub. No stopwatch, no judges. If your number is below the record, it becomes the record.</p></div>
  </section>
  ${closedList(site)}` };
}

function missing(what) {
  return { title: "Not found", html: `<section class="band"><div class="wrap"><h1>No such ${what}</h1>
    <p class="intro">The link may be old or mistyped.</p><p class="acts"><a class="btn" href="#/">See all problems</a></p></div></section>` };
}

function history(p, l) {
  const rows = [...l.submissions].reverse();
  const body = rows.map((s, i) => `<tr${i >= SHOWN ? " data-extra hidden" : ""}>
    <td><a href="#/submission/${esc(p.id)}/${esc(s.id)}">${esc(s.id)}</a><small>${time(s.recordedAt)}</small></td>
    <td>${person(s.account)}</td>
    <td class="n wide">${num(s.bound)}</td>
    <td class="n wide">${cmp(s.points, "0") > 0 ? `${num(s.recordBefore)} → ${num(s.recordAfter)}` : `stays ${num(s.recordAfter)}`}</td>
    <td class="n pts">${num(s.points)}</td></tr>`).join("");
  return `<div class="listing"><table class="log"><thead><tr><th>Submission</th><th>Account</th><th class="n wide">Proved</th><th class="n wide">Record</th><th class="n">Points</th></tr></thead>
    <tbody>${body}</tbody></table>${rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : ""}</div>`;
}

export function problem(site, gh, id) {
  const p = site.problems.find((x) => x.id === id);
  if (!p) return missing("problem");
  const l = site.ledgers[id], w = words(site, p), king = holder(l);
  const by = king
    ? `Held by ${person(king.account)} since ${time(king.recordedAt)}`
    : `Set by the reference program. Nobody has beaten it yet.`;
  const act = isOpen(p)
    ? `<a class="btn" href="#/submit/${esc(p.id)}">Beat ${num(l.record)}</a>`
    : `<a class="btn quiet" href="#/">See the open problems</a>`;
  return { title: p.title, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/">Problems</a> / ${esc(p.id)}</p>
    <div class="split"><div><h1>${esc(p.title)}</h1><p class="intro">${esc(w.plain)}</p>${isOpen(p) ? "" : `<p class="intro shut">${esc(p.closed)}</p>`}<div class="exs">${examples(w)}</div></div>
      <div class="record"><strong${plain(l.record).length > 6 ? ' class="long"' : ""}>${num(l.record)}</strong><span>average steps, the record to beat</span><span class="by">${by}</span></div></div>
    ${tape(p, l)}
  </div></section>
  <div class="wrap page">
    <section><h2>Leaderboard</h2>${board(l)}</section>
    <aside class="facts"><dl>
        <div><dt>Points won so far</dt><dd>${num(l.issued)}</dd></div>
        <div><dt>Most that can still be won</dt><dd>${num(l.record)}</dd></div>
        <div><dt>Submissions</dt><dd>${l.submissions.length}</dd></div></dl>
      <p>One point is one step off the average. Nothing can take fewer than 0 steps, so what is left on the tape is the most that can still be won.</p>
      ${act}</aside>
    ${l.submissions.length ? `<section class="full"><h2>How the record fell</h2>${steps(p, l)}${history(p, l)}</section>` : ""}
    <section class="full exact"><h2>The exact problem</h2>
      <div class="cols"><div><h3>Task</h3><p>${esc(p.summary)}</p>${w.note ? `<p>${esc(w.note)}</p>` : ""}</div>
      <div>${w.likely ? `<h3>Which inputs count most</h3><p>${esc(w.likely)}</p>` : ""}</div>
      <div><h3>Limits</h3><p>The program may be at most ${p.sizeCap.toLocaleString("en-US")} bytes long, so it cannot store every answer. Checking the proof may take Lean at most ${big(p.budget * 1000)} heartbeats, its own measure of work.</p></div></div>
      <p>The definition that counts is the Lean one: <a href="${gh(`blob/main/${p.module.replaceAll(".", "/")}.lean`)}"><code>${esc(p.problemConst)}</code></a>.</p>
    </section>
    ${(site.references || {})[p.id] ? scheme(site.references[p.id], `programs/${encodeURIComponent(p.id)}.scm`, `${p.id}-reference.scm`,
      `This is the reference program, which set the starting record of ${num(l.initialRecord)}.`) : ""}
  </div>` };
}

// A program as R5RS Scheme: shown on request, with a link to download the file.
function scheme(text, href, name, intro) {
  return `<section class="full scheme"><h2>The program in Scheme</h2>
    <p>${intro} It runs as it is in any R5RS Scheme: the file defines <code>vector-&gt;number</code> and <code>number-&gt;vector</code> first, because R5RS does not have them.</p>
    <p class="acts"><a class="btn quiet" href="${esc(href)}" download="${esc(name)}">Download ${esc(name)}</a></p>
    <details><summary>View the code</summary>${code(text)}</details></section>`;
}

export function submission(site, gh, pid, sid) {
  const p = site.problems.find((x) => x.id === pid), l = site.ledgers[pid];
  const s = p && l.submissions.find((x) => x.id === sid);
  if (!s) return missing("submission");
  const v = s.verdict || {}, file = `submissions/${pid}/${sid}/Submission.lean`, won = cmp(s.points, "0") > 0;
  const then = { ...l, record: s.recordAfter, submissions: l.submissions.slice(0, l.submissions.indexOf(s) + 1) };
  const row = (k, val) => `<div><dt>${k}</dt><dd>${val}</dd></div>`;
  return { title: `${sid}, ${p.title}`, html: `
  <section class="band"><div class="wrap">
    <p class="crumb"><a href="#/">Problems</a> / <a href="#/problem/${esc(pid)}">${esc(pid)}</a> / ${esc(sid)}</p>
    <div class="split"><div><h1>${won ? `${num(s.recordBefore)} down to ${num(s.recordAfter)}` : `Proved ${num(s.bound)}, record stays`}</h1>
      <p class="intro">${won
        ? `This submission proved that a program for <a href="#/problem/${esc(pid)}">${esc(p.title)}</a> takes at most ${num(s.bound)} steps on average.`
        : `The proof is correct, but ${num(s.bound)} is not below the record of ${num(s.recordBefore)}, so it earned nothing.`}</p>
      <p class="by">${person(s.account)} on ${time(s.recordedAt)}</p></div>
      <div class="record"><strong${plain(s.points).length > 6 ? ' class="long"' : ""}>${num(s.points)}</strong><span>${s.points === "1" ? "point" : "points"} earned</span></div></div>
    ${tape(p, then, { focus: won ? s.id : null, link: false })}
    <p class="story">The tape as it stood right after this submission.</p>
  </div></section>
  <div class="wrap block">${s.scheme
    ? scheme(s.scheme, `data/programs/${encodeURIComponent(pid)}/${encodeURIComponent(sid)}.scm`, `${pid}-${sid}.scm`,
      "This is the program that the checker certified, printed from the checked proof.")
    : `<section class="full scheme"><h2>The program in Scheme</h2><p>${isOpen(p)
      ? "This submission has no Scheme file yet."
      : "This version took programs in an earlier language that is not R5RS Scheme, so there is no Scheme file. The program is in the Lean file below."}</p></section>`}
    <div class="cols two">
    <div><h2>Read it</h2><dl class="rows">
      ${row("Program and proof", `<a href="${gh(`blob/data/${file}`)}">Submission.lean</a>`)}
      ${row("Pull request", `<a href="${gh(`pull/${encodeURIComponent(s.pr)}`)}">#${esc(s.pr)}</a>`)}
      ${row("Recorded in", `<a href="${gh(`commits/data/${file}`)}">this commit</a>`)}</dl></div>
    <div><h2>How it was checked</h2><dl class="rows">
      ${row("Checker version", `<a href="${gh(`commit/${encodeURIComponent(s.checkedBy)}`)}"><code>${esc(String(s.checkedBy).slice(0, 10))}</code></a>`)}
      ${row("Lean", `${esc((/version ([\d.]+)/.exec(v.lean || "") || [])[1] || v.lean || "unknown")}, with Mathlib <code>${esc(String(v.mathlib || "").slice(0, 10))}</code>`)}
      ${row("Work to check", `${big((v.heartbeats || 0) * 1000)} of ${big((v.budget || 0) * 1000)} heartbeats allowed`)}
      ${row("Basic assumptions", (v.axioms || []).map((a) => `<code>${esc(a)}</code>`).join(", ") || "none")}
      ${v.exportSha256 ? row("Fingerprint", `<code>${esc(v.exportSha256)}</code><small>Of the text the checker read${String(v.exportRun || "").startsWith("https://github.com/") ? `, from <a href="${esc(v.exportRun)}">this build</a>` : ""}. <a href="${gh("blob/main/scripts/reproduce.sh")}">Check it yourself</a>.</small>`) : ""}</dl></div>
  </div></div>` };
}
