// Better Bound website. Everything shown comes from data/site.json, which the
// build put next to this file from the repository's data branch.
"use strict";

let SITE = null;

function esc(s) {
  return String(s).replace(/[&<>"']/g, (c) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  }[c]));
}

// Exact rationals written "a" or "a/b"; shown as given, plus a decimal.
function ratValue(s) {
  const [n, d] = String(s).split("/");
  return Number(n) / (d ? Number(d) : 1);
}
function showRat(s) {
  const v = ratValue(s);
  return String(s).includes("/") ? `${esc(s)} <span class="muted">(${v.toPrecision(6)})</span>` : esc(s);
}

function gh(path) { return `https://github.com/${SITE.repository}/${path}`; }

function ledgerOf(id) { return SITE.ledgers[id]; }

function home() {
  const cards = SITE.problems.map((p) => {
    const l = ledgerOf(p.id);
    return `<div class="card">
      <h3><a href="#/problem/${esc(p.id)}">${esc(p.title)}</a></h3>
      <div class="muted"><code>${esc(p.id)}</code></div>
      <div class="stats">
        <div class="stat"><div class="v">${showRat(l.record)}</div><div class="k">record (steps)</div></div>
        <div class="stat"><div class="v">${showRat(l.issued)}</div><div class="k">points issued</div></div>
        <div class="stat"><div class="v">${l.submissions.length}</div><div class="k">submissions</div></div>
      </div>
    </div>`;
  }).join("");
  return `<h1>Problems</h1>
    <p>Each problem has one record: the lowest proven bound on a program's expected
    number of machine steps. A submission that proves a lower bound earns the
    difference as points on that problem. Points from different problems are never
    added together, so there is no overall ranking.</p>
    <div class="cards">${cards}</div>`;
}

function problem(id) {
  const p = SITE.problems.find((x) => x.id === id);
  if (!p) return `<h1>Unknown problem</h1><p><a href="#/">All problems</a></p>`;
  const l = ledgerOf(id);
  const board = [...l.balances].sort((a, b) => ratValue(b.points) - ratValue(a.points));
  const boardRows = board.length
    ? board.map((b, i) => `<tr><td class="num">${i + 1}</td>
        <td><a href="https://github.com/${esc(b.account)}">${esc(b.account)}</a></td>
        <td class="num">${showRat(b.points)}</td></tr>`).join("")
    : `<tr><td colspan="3" class="muted">Nobody has earned points yet.</td></tr>`;
  const hist = [...l.submissions].reverse();
  const histRows = hist.length
    ? hist.map((s) => `<tr>
        <td>${esc(s.recordedAt)}</td>
        <td><a href="#/submission/${esc(id)}/${esc(s.id)}">${esc(s.id)}</a></td>
        <td>${esc(s.account)}</td>
        <td class="num">${showRat(s.bound)}</td>
        <td class="num">${showRat(s.points)}</td>
        <td class="num">${showRat(s.recordAfter)}</td></tr>`).join("")
    : `<tr><td colspan="6" class="muted">No submissions yet.</td></tr>`;
  return `<p><a href="#/">All problems</a></p>
    <h1>${esc(p.title)}</h1>
    <p>${esc(p.summary)}</p>
    <div class="stats">
      <div class="stat"><div class="v">${showRat(l.record)}</div><div class="k">current record</div></div>
      <div class="stat"><div class="v">${showRat(l.initialRecord)}</div><div class="k">starting record B₀</div></div>
      <div class="stat"><div class="v">${showRat(l.issued)}</div><div class="k">points issued</div></div>
      <div class="stat"><div class="v">${p.sizeCap.toLocaleString()}</div><div class="k">size cap (bytes)</div></div>
      <div class="stat"><div class="v">${p.budget.toLocaleString()}</div><div class="k">proof budget (thousand heartbeats)</div></div>
    </div>
    <p class="muted">The problem is defined in Lean as <code>${esc(p.problemConst)}</code>, in
      <a href="${gh(`blob/main/${p.module.replaceAll(".", "/")}.lean`)}">${esc(p.module)}</a>.
      At most ${showRat(l.record)} more points can ever be issued, because the record cannot go below 0.</p>
    <h2>Points</h2>
    <table><tr><th class="num">#</th><th>Account</th><th class="num">Points</th></tr>${boardRows}</table>
    <h2>History</h2>
    <table><tr><th>Recorded</th><th>Submission</th><th>Account</th><th class="num">Bound</th>
      <th class="num">Points</th><th class="num">Record after</th></tr>${histRows}</table>`;
}

function submission(pid, sid) {
  const l = ledgerOf(pid);
  const s = l && l.submissions.find((x) => x.id === sid);
  if (!s) return `<h1>Unknown submission</h1><p><a href="#/">All problems</a></p>`;
  const v = s.verdict || {};
  const file = `submissions/${pid}/${sid}/Submission.lean`;
  return `<p><a href="#/problem/${esc(pid)}">Back to ${esc(pid)}</a></p>
    <h1>${esc(pid)} / ${esc(sid)}</h1>
    <table>
      <tr><th>Account</th><td><a href="https://github.com/${esc(s.account)}">${esc(s.account)}</a></td></tr>
      <tr><th>Certified bound</th><td>${showRat(s.bound)} steps expected</td></tr>
      <tr><th>Points earned</th><td>${showRat(s.points)}</td></tr>
      <tr><th>Record before and after</th><td>${showRat(s.recordBefore)} → ${showRat(s.recordAfter)}</td></tr>
      <tr><th>Files</th><td><a href="${gh(`blob/data/${file}`)}">${esc(file)}</a></td></tr>
      <tr><th>Recorded in</th><td><a href="${gh(`commits/data/${file}`)}">the data branch commit that added it</a></td></tr>
      <tr><th>Pull request</th><td><a href="${gh(`pull/${esc(s.pr)}`)}">#${esc(s.pr)}</a></td></tr>
      <tr><th>Checked by main at</th><td><a href="${gh(`commit/${esc(s.checkedBy)}`)}"><code>${esc(String(s.checkedBy).slice(0, 12))}</code></a></td></tr>
      <tr><th>Lean / Mathlib</th><td>${esc(v.lean || "")} / <code>${esc(String(v.mathlib || "").slice(0, 12))}</code></td></tr>
      <tr><th>Checked text form</th><td>${v.exportSha256 ? `SHA-256 <code>${esc(String(v.exportSha256).slice(0, 16))}…</code>` : "not recorded"}${String(v.exportRun || "").startsWith("https://github.com/") ? `, from <a href="${esc(v.exportRun)}">this build</a>` : ""}</td></tr>
      <tr><th>Axioms used</th><td>${esc((v.axioms || []).join(", ") || "none")}</td></tr>
      <tr><th>Proof checking</th><td>${esc(v.heartbeats)} of ${esc(v.budget)} thousand kernel heartbeats</td></tr>
      <tr><th>Recorded</th><td>${esc(s.recordedAt)}</td></tr>
    </table>`;
}

function submitGuide() {
  return `<h1>How to submit</h1>
  <p>A submission is a pull request to <a href="${gh("")}">${esc(SITE.repository)}</a> that adds
  exactly one file:</p>
  <pre>submissions/&lt;problem&gt;/&lt;your-id&gt;/Submission.lean</pre>
  <p>The id is your choice: lowercase letters, digits and dashes, unused for that problem.
  The file imports the problem's module and proves one theorem, named
  <code>BetterBoundSubmission.certificate</code>, that states</p>
  <pre>BetterBound.Certified &lt;problem&gt; &lt;program&gt; NUM DEN</pre>
  <p>with NUM and DEN written as numbers. That one statement says the program fits the
  size cap, halts with a correct answer on every valid input, and has an expected cost
  of at most NUM/DEN steps. For example, for <code>contains-one</code>:</p>
  <pre>import BetterBound.Problems.ContainsOne
open BetterBound BetterBound.Problems.ContainsOne
namespace BetterBoundSubmission

def program : Program := [ ... ]

theorem certificate : Certified problem program 7 1 := ...

end BetterBoundSubmission</pre>
  <p>Complete examples are in
  <a href="${gh("blob/main/test-submissions/contains-one/tonum/Submission.lean")}">test-submissions/contains-one/tonum</a>
  and <a href="${gh("blob/main/test-submissions/sort-bytes/tighter/Submission.lean")}">test-submissions/sort-bytes/tighter</a>.</p>
  <h2>Writing programs</h2>
  <p>You can write the program as a list of machine instructions, or in the Scheme-like
  language of <a href="${gh("blob/main/BetterBound/Lang.lean")}">BetterBound.Lang</a>,
  which translates to machine instructions and charges exactly the instructions it runs:</p>
  <pre>open BetterBound.Lang
def body : Stmt := [bb| (begin
  (vector-length 1 0) (const 2 0)
  (while (≠ 2 1) (vector-ref 3 0 2) (inc 2))) ]
def program' : Program := program body</pre>
  <p>Its rules, such as <code>Big.loop_ne_step</code>, state the exact cost of each
  construct, so proofs reason about loops and branches without looking at jump targets.
  The <a href="${gh("blob/main/BetterBound/Problems/SortBytes/Reference.lean")}">sorting
  reference program</a> is written and proved this way.
  You can check a submission on your own computer first with
  <code>scripts/check-submission.sh contains-one path/to/Submission.lean</code>.</p>
  <h2>What happens next</h2>
  <ol>
    <li>GitHub compiles your file on a fresh machine that cannot write to the repository.</li>
    <li>A second job sends every declaration through Lean's kernel under the problem's
      proof-checking budget, checks the statement, and checks that only the axioms
      <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> are used.
      <code>sorry</code>, <code>native_decide</code> and added axioms are rejected.</li>
    <li>If it is accepted, a third job records it on the <code>data</code> branch, credits
      points to the GitHub account that opened the pull request, comments the result, and
      closes the pull request. This site then rebuilds.</li>
  </ol>
  <p>If it is rejected, the bot comments why. Push a fix to the same pull request to try again.</p>`;
}

function rules() {
  return `<h1>Rules</h1>
  <p>The full design is in the <a href="${gh("blob/main/README.md")}">README</a> and the
  <a href="${gh("tree/main/docs/intent-records")}">intent records</a>. In short:</p>
  <ul>
    <li>Programs run on one machine defined in Lean. Registers hold whole numbers or
      references to bit vectors. Each instruction costs one step; making a vector of n
      cells, and converting between numbers and vectors, cost 1 + 2n steps.</li>
    <li>A program's score is its expected number of steps, averaged over all valid inputs
      with the problem's probabilities. Lower is better.</li>
    <li>A submission proves an upper bound S on its program's score. If S is below the
      record B, the record becomes S and the submitter earns B − S points.</li>
    <li>Points belong to one problem. They are never added across problems.</li>
    <li>Changing a problem's distribution, size cap, encoding or the machine makes a new
      problem with its own identifier and its own record.</li>
  </ul>`;
}

function route() {
  const parts = (location.hash.replace(/^#\/?/, "") || "").split("/").map(decodeURIComponent);
  let html;
  if (parts[0] === "problem" && parts[1]) html = problem(parts[1]);
  else if (parts[0] === "submission" && parts[2]) html = submission(parts[1], parts[2]);
  else if (parts[0] === "submit") html = submitGuide();
  else if (parts[0] === "rules") html = rules();
  else html = home();
  document.getElementById("app").innerHTML = html;
  window.scrollTo(0, 0);
}

fetch("data/site.json").then((r) => r.json()).then((site) => {
  SITE = site;
  const commit = site.dataCommit
    ? ` from data commit <a href="${gh(`commit/${esc(site.dataCommit)}`)}"><code>${esc(site.dataCommit.slice(0, 12))}</code></a>`
    : "";
  document.getElementById("footer").innerHTML =
    `Built ${esc(site.builtAt)}${commit}. This site only shows what is in the
     <a href="${gh("")}">repository</a>.`;
  window.addEventListener("hashchange", route);
  route();
}).catch((e) => {
  document.getElementById("app").innerHTML = `<p>Could not load the records: ${esc(e)}</p>`;
});
