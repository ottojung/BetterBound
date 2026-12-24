// The two pages of explanation: how it works, and how to submit.
import { num, plain, rat } from "./num.js";
import { esc, code } from "./text.js";
import { tape } from "./tape.js";

// The story of docs/overview.md, as a ledger the tape can draw.
const STORY = [
  ["Alice", "10", "8", "2", "Alice finds a faster program and proves it takes at most 8 steps on average. She cuts 2 steps off the tape and earns 2 points."],
  ["Carol", "8", "15/2", "1/2", "Carol writes no new program. She looks closer at Alice's and proves it really takes at most 7.5. A better proof counts as much as a better program, so she earns 0.5."],
  ["Bob", "15/2", "15/2", "0", "Bob has a different program, also proved at 7.5. That equals the record and does not beat it, so he earns nothing."],
  ["Dave", "15/2", "6", "3/2", "Dave proves 6 and earns 1.5. Going to 7 first and then to 6 would have paid the same, so there is no gain in splitting a cut."],
];

export function how(site, gh) {
  const p = { id: "example", title: "an example problem" };
  const subs = STORY.map(([account, recordBefore, recordAfter, points]) =>
    ({ id: account, account, recordBefore, recordAfter, points, bound: recordAfter, recordedAt: "" }));
  const at = (i) => ({ initialRecord: "10", record: i ? subs[i - 1].recordAfter : "10", submissions: subs.slice(0, i) });
  const scenes = STORY.map(([who, , , points, text], i) => `<li>
      <div><h3>${who} <b>${points === "0" ? "no points" : `+${plain(points)}`}</b></h3><p>${text}</p></div>
      ${tape(p, at(i + 1), { size: "mini", focus: points === "0" ? null : who, link: false })}</li>`).join("");
  return { title: "How it works", html: `
  <section class="band"><div class="wrap"><h1>How it works</h1>
    <p class="intro">A <b>step</b> is one instruction of a simple, imaginary computer. A program's <b>score</b> is how many steps it takes on average. A problem's <b>record</b> is the lowest score anyone has proved. A <b>point</b> is one step taken off the record.</p></div></section>
  <div class="wrap block"><h2>Four people, one problem</h2>
    <p class="lede">Say a problem starts with a plain program that takes at most 10 steps on average.</p>
    <ol class="scenes"><li><div><h3>Start</h3><p>The tape is 10 steps long. Nobody has points yet.</p></div>${tape(p, at(0), { size: "mini", link: false })}</li>${scenes}</ol>
    <p class="lede">The leaderboard now reads Alice 2, Dave 1.5, Carol 0.5. That makes 4 points, exactly the length cut off the tape.</p></div>
  <div class="wrap block"><h2>The rules</h2><div class="cols">
    <div><h3>Right every time</h3><p>A program must give the correct answer on every possible input, even the very unlikely ones. One wrong answer and the submission is rejected.</p></div>
    <div><h3>Proved, not measured</h3><p>There is no benchmark run. The number of steps is worked out in a proof, and a computer checks every line of it.</p></div>
    <div><h3>Averages follow the odds</h3><p>Each problem says how likely each input is. If half of all inputs are empty lists, one step saved on the empty list lowers the average by half a step.</p></div>
    <div><h3>Every step has a price</h3><p>Programs are written in a small part of R5RS Scheme. Adding 1, comparing two numbers, declaring a variable or reading one bit costs 1 step. Making a row of n bits costs 1 + 2n, and so does turning such a row into a number or back. An <code>if</code>, or one round of a loop, costs the jumps it makes, 1 or 2 steps.</p></div>
    <div><h3>One board per problem</h3><p>Points belong to the problem they were earned on and are never added up across problems. There is no overall ranking.</p></div>
    <div><h3>Problems do not change</h3><p>A change to a problem's inputs, limits or prices makes a new problem, with its own record and its own board. Old results stay as they are.</p></div></div>
    <p>The full design is in the <a href="${gh("blob/main/README.md")}">README</a> and the <a href="${gh("tree/main/docs/intent-records")}">intent records</a>.</p>
    <p class="acts"><a class="btn" href="#/submit">Try to beat a record</a></p></div>` };
}

const TEMPLATE = {
  "contains-one-v3": ["contains-one-v3/tonum", "a faster program for this problem, proved at 9 steps"],
  "sort-bytes-v3": ["sort-bytes-v3/tighter", "a closer proof about the sorting program, at 575 steps"],
};

export function submit(site, gh, id) {
  const open = site.problems.filter((x) => !x.closed);
  const p = open.find((x) => x.id === id) || open[open.length - 1];
  const l = site.ledgers[p.id], ns = p.problemConst.replace(/\.problem$/, "");
  const { n, d } = rat(l.record);
  const below = d === 1n && n > 0n ? `${n - 1n} 1` : "NUM DEN";
  const pick = open.map((x) =>
    `<a href="#/submit/${esc(x.id)}"${x.id === p.id ? ' aria-current="true"' : ""}>${esc(x.title)}</a>`).join("");
  const ex = TEMPLATE[p.id];
  const guide = gh("blob/main/docs/submitting.md");
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">A submission is one Lean file in one pull request on GitHub. The points go to the account that opens it.</p>
    <div class="pick" role="group" aria-label="Problem">${pick}</div></div></section>
  <div class="wrap block guide">
    <section><h2>Write one file</h2><div>
      <p>Fork <a href="${gh("")}">${esc(site.repository)}</a> and add this file. The folder name is yours to choose: lowercase letters, digits and dashes.</p>
      ${code(`submissions/${p.id}/your-folder-name/Submission.lean`)}
      <p>It holds your program, written in Scheme, and one theorem named <code>certificate</code>. The record is ${num(l.record)}, so the two numbers at the end, a fraction written as top and bottom, have to come to less than that.</p>
      ${code(`import ${p.module}

open BetterBound BetterBound.Scheme ${ns}

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (solve input)
  (define answer 0)
  ...
  answer)"

theorem certificate : Certified problem program ${below} := by
  ...

end BetterBoundSubmission`)}
      <p>In <code>(define (solve input) … answer)</code>, the input arrives in <code>input</code>, and whatever <code>answer</code> holds at the end is the answer. ${ex ? `A complete file to start from: <a href="${gh(`blob/main/test-submissions/${ex[0]}/Submission.lean`)}">${ex[1]}</a>. ` : ""}The <a href="${gh("blob/main/BetterBound/Scheme.lean")}">language</a> is a small part of R5RS Scheme: <code>define</code>, <code>set!</code>, <code>if</code>, <code>begin</code>, loops written as a procedure that calls itself last, and the vector operations, each with a known price. It runs unchanged in an ordinary R5RS Scheme. A list of raw machine instructions is not accepted.</p></div></section>
    <section><h2>Check it at home</h2><div><p>With <a href="https://lean-lang.org/install/">Lean installed</a>, this gives the same verdict the site's checker will give.</p>
      ${code(`lake exe cache get
lake build
scripts/check-submission.sh ${p.id} path/to/Submission.lean`)}</div></section>
    <section><h2>Open a pull request</h2><div><p>From here it runs by itself.</p>
      <ol class="flow"><li><b>Compile.</b> GitHub compiles your file on a fresh machine that cannot change anything here.</li>
        <li><b>Check.</b> A second machine sends every line of the proof through Lean's kernel. Unfinished proofs (<code>sorry</code>), <code>native_decide</code> and extra axioms are turned away.</li>
        <li><b>Record.</b> If it passes, your file and your points are saved in the repository and this site updates a few minutes later.</li></ol>
      <p>If it is turned away, a comment says why. Push a fix to the same pull request and it is checked again.</p></div></section>
    <section><h2>Working with an AI agent?</h2><div><p>Give it this. The guide it points to has everything on this page and more.</p>
      ${code(`Read ${guide} and lower the record on ${p.id} (now ${plain(l.record)} steps). Prove it in Lean and check it with scripts/check-submission.sh before opening a pull request.`)}</div></section>
  </div>` };
}
