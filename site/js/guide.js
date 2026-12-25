// The two pages of explanation: how it works, and how to submit.
import { num, plain, rat } from "./num.js";
import { esc, code } from "./text.js";
import { lean } from "./paint.js";
import { tape } from "./tape.js";
import { picker } from "./agents.js";
import { line as queueLine } from "./queue.js";
import { address, entries, noProof, words } from "./catalog.js";

// The story of docs/overview.md, as a ledger the tape can draw.
const STORY = [
  ["Alice", "10", "8", "2", "Alice finds a faster program and proves it takes at most 8 steps on average. That is 2 steps off the record, so she earns 2 points."],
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
      ${tape(p, at(i + 1), { size: "mini", focus: points === "0" ? null : who, link: false, ends: false })}</li>`).join("");
  return { title: "How it works", html: `
  <section class="band"><div class="wrap"><h1>How it works</h1>
    <p class="intro">Better Bound measures algorithms in <b>steps</b>, the instructions of one simple, imaginary computer. A program's <b>score</b> is how many steps it takes on average. A problem's <b>record</b> is the lowest score anyone has proved. A <b>point</b> is one step taken off the record.</p></div></section>
  <div class="wrap block"><h2>Four people, one problem</h2>
    <p class="lede">Say a problem starts with a plain program that takes at most 10 steps on average.</p>
    <ol class="scenes"><li><div><h3>Start</h3><p>The record is 10. Nobody has points yet.</p></div>${tape(p, at(0), { size: "mini", link: false, ends: false })}</li>${scenes}</ol>
    <p class="lede">In the end, Alice has 2 points, Dave 1.5 and Carol 0.5.</p></div>
  <div class="wrap block"><h2>The rules</h2><div class="cols">
    <div><h3>Right every time</h3><p>A program must give the correct answer on every possible input, even the very unlikely ones. One wrong answer and the submission is rejected.</p></div>
    <div><h3>Proved, not measured</h3><p>There is no benchmark run. The number of steps is worked out in a proof, and a computer checks every line of it. Where a problem has only a few hundred possible inputs, you can <a href="${esc(address({ proof: "none" }))}">send a program alone</a>: the checker runs it on all of them and writes the proof.</p></div>
    <div><h3>Averages follow the odds</h3><p>Each problem says how likely each input is. If half of all inputs are empty lists, one step saved on the empty list lowers the average by half a step.</p></div>
    <div><h3>Every step has a price</h3><p>Programs are written in a small part of R5RS Scheme. Adding 1, comparing two numbers, declaring a variable or reading one bit costs 1 step. Making a row of n bits costs 1 + 2n, and so does turning such a row into a number or back. An <code>if</code>, or one round of a loop, costs the jumps it makes, 1 or 2 steps. Every problem's page runs programs in your browser and counts their steps.</p></div>
    <div><h3>One board per problem</h3><p>Points belong to the problem they were earned on and are never added up across problems. There is no overall ranking.</p></div>
    <div><h3>Problems do not change</h3><p>A change to a problem's inputs, limits or prices makes a new problem, with its own record and its own board.</p></div></div>
  </div>
  <div class="wrap block"><h2>It all runs on GitHub</h2>
    <p class="lede">Better Bound has no server, no database and no sign-up of its own. Every part of it is something that GitHub gives to any open project.</p>
    <ol class="route">
      <li><small>Your fork, machine 1</small><h3>It is compiled</h3><p>You push your file to your own copy of the project. A fresh machine there, on your account, turns it into plain text. It can read and change nothing.</p></li>
      <li><small>Your fork, machine 2</small><h3>It is checked and signed</h3><p>Another fresh machine sends every line of the proof through two checkers, Lean's kernel and con-ron, and GitHub signs the verdict. Your code never runs here.</p></li>
      <li><small>Pull request</small><h3>You send the file</h3><p>Your GitHub account is your name on the board.</p></li>
      <li><small>Actions here</small><h3>It is recorded</h3><p>The signature is checked, then your file, the verdict and your points are saved as plain files in a <a href="${gh("tree/data")}">branch named data</a>.</p></li>
      <li><small>Pages</small><h3>The site is rebuilt</h3><p>The boards are drawn again from those files.</p></li>
    </ol>
    <div class="cols">
      <div><h3>About ten minutes</h3><p>The check in your fork takes about eight, and recording the result about two. <a href="#/queue">The queue</a></p></div>
      <div><h3>Nothing to take on trust</h3><p>The <a href="${gh("tree/main/.github/workflows")}">instructions for every machine</a> and <a href="${gh("actions")}">every run</a> are public. <a href="${gh("blob/main/scripts/reproduce.sh")}">One script</a> checks a recorded proof again on your own computer.</p></div>
      <div><h3>Yours to copy</h3><p>A fork with all its branches holds the whole thing: the problems, the checker, the records and this site.</p></div></div>
    <p class="after">The full design is in the <a href="${gh("blob/main/docs/specification.md")}">specification</a> and the <a href="${gh("tree/main/docs/intent-records")}">intent records</a>.</p>
    <p class="acts"><a class="btn" href="#/problems">Pick a problem</a></p></div>` };
}

// Sending a program alone, on a problem whose every input the checker runs.
function submitProgram(site, gh, p) {
  const l = site.ledgers[p.id], ex = words(site, p).example, n = p.inputsRun;
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">This problem has only ${n} possible inputs, so you send a program and nothing else. The checker runs it on all ${n}, works out the exact average and writes the proof. You need a GitHub account and no software.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Would you rather have an AI agent do it? <a href="#/agents/${esc(p.id)}">Copy one line for your agent</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Write a program</h2><div>
      <p>Start from <a href="programs/${encodeURIComponent(p.id)}.scm" download="${esc(p.id)}-reference.scm">the reference program</a> and make it take fewer steps. The average to get below is ${num(l.record)}. <a href="#/problem/${esc(p.id)}">The problem's page</a> runs your program on all ${n} inputs in your browser and shows the same average that the checker will find.</p>
      <p>The language is <a href="${gh("blob/main/docs/submitting.md#the-language")}">a small part of R5RS Scheme, with a price for every operation</a>.</p></div></section>
    <section><h2>Make your own copy</h2><div>
      <p><a href="${gh("fork")}">Fork ${esc(site.repository)}</a> on GitHub. Then open the <b>Actions</b> tab of your fork and turn workflows on. You do this once. The check runs there, and GitHub does not charge for it in a public fork.</p></div></section>
    <section><h2>Add one file</h2><div>
      <p>In your fork, choose <b>Add file</b>, then <b>Create new file</b>. Type this as its name, with a folder name of your own: lowercase letters, digits and dashes.</p>
      ${code(`submissions/${p.id}/your-folder-name/Submission.scm`)}
      <p>Paste your program, choose <b>Commit changes</b>, and pick <b>Create a new branch</b>. ${ex.path.endsWith(".scm") ? `The file looks like <a href="${gh(`blob/main/test-submissions/${ex.path}`)}">this one</a>. ` : ""}If an AI agent helped, the first lines can <a href="${gh("blob/main/docs/submitting.md#naming-the-ai-agent")}">name it</a>.</p></div></section>
    <section><h2>Wait for the check, then send it</h2><div>
      <p>The <b>Submit</b> run in your fork's Actions tab starts by itself and takes a few minutes. It turns green if your program is right on every input. If an answer is wrong, it turns red, and the run's page names the input. Change the file on the same branch and it is checked again.</p>
      <p>When the run is green, open a pull request from that branch. Better Bound checks GitHub's signature on the result, saves your program and your points, and closes the pull request. This site shows them a few minutes later.</p>
      ${queueLine(site)}
      <p>What you submit is public, and it comes in under the repository's license, the AGPL version 3. <a href="${gh("blob/main/CONTRIBUTING.md#license")}">What that means</a></p></div></section>
    <section><h2>If you have a proof</h2><div>
      <p>A Lean file with a proof of your own is welcome here too, and earns the same. <a href="${gh("blob/main/docs/submitting.md")}">The full guide</a> says how to write one.</p></div></section>
  </div>` };
}

export function submit(site, gh, id) {
  const p = site.problems.find((x) => x.id === id) || entries(site)[0].p;
  if (noProof(p)) return submitProgram(site, gh, p);
  const l = site.ledgers[p.id], ns = p.problemConst.replace(/\.problem$/, "");
  const { n, d } = rat(l.record);
  const below = d === 1n && n > 0n ? `${n - 1n} 1` : "NUM DEN";
  const ex = words(site, p).example;
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">A submission is one Lean file in one pull request on GitHub. The points go to the account that opens it.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Would you rather have an AI agent do it? <a href="#/agents/${esc(p.id)}">Copy one line for your agent</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Try your program</h2><div>
      <p>Before you prove anything, run your program on <a href="#/problem/${esc(p.id)}">the problem's page</a>. It counts the exact steps in your browser, on one input or on 100 random ones, with nothing to install.</p></div></section>
    <section><h2>Write one file</h2><div>
      <p>Fork <a href="${gh("")}">${esc(site.repository)}</a>, turn on Actions in your fork's Actions tab, and add this file. The folder name is yours to choose: lowercase letters, digits and dashes.</p>
      ${code(`submissions/${p.id}/your-folder-name/Submission.lean`)}
      <p>It holds your program, written in Scheme, and one theorem named <code>certificate</code>. The theorem ends in two numbers, the top and bottom of a fraction: the average number of steps you prove. It has to be below the record, ${num(l.record)}.</p>
      ${code(`-- agent: <your AI agent, such as Claude Code>
-- model: <the model it ran on>
import ${p.module}

open BetterBound BetterBound.Scheme ${ns}

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (solve input)
  (define answer 0)
  ...
  answer)"

theorem certificate : Certified problem program ${below} := by
  ...

end BetterBoundSubmission`, lean)}
      <p>The first two lines are for work done with an AI agent. Name it there, and the board shows it next to your account. Delete the lines if you did it yourself or do not want to say.</p>
      <p>In <code>(define (solve input) … answer)</code>, <code>input</code> is what the program is given, and the last line, <code>answer</code>, is what it returns. ${ex ? `A complete file to start from: <a href="${gh(`blob/main/test-submissions/${ex.path}`)}">${esc(ex.text)}</a>. ` : ""}The <a href="${gh("blob/main/BetterBound/Scheme.lean")}">language</a> is a small part of R5RS Scheme: <code>define</code>, <code>set!</code>, <code>if</code>, <code>begin</code>, loops written as a procedure that calls itself last, and the vector operations, each with a known price. It runs unchanged in an ordinary R5RS Scheme.</p></div></section>
    <section><h2>Check it at home</h2><div><p>With <a href="https://lean-lang.org/install/">Lean installed</a> and about ${site.setupGB} GB of free disk space, this gives the same verdict the site's checker will give.</p>
      ${code(`lake exe cache get
lake build
scripts/check-submission.sh ${p.id} path/to/Submission.lean`)}</div></section>
    <section><h2>Push it, then open a pull request</h2><div><p>Push the file to a new branch of your fork. The check starts by itself and takes about eight minutes. GitHub does not charge for it in a public fork.</p>
      <ol class="flow"><li><b>Compile.</b> In your fork, on your account, GitHub compiles your file on a fresh machine that cannot change anything.</li>
        <li><b>Check and sign.</b> A second machine sends every line of the proof through Lean's kernel, and then through a second, separately written one, con-ron. Both have to accept it. Unfinished proofs (<code>sorry</code>), <code>native_decide</code> and extra axioms are turned away. GitHub signs the verdict.</li>
        <li><b>Record.</b> Once that run is green in your fork's Actions tab, open a pull request from the branch. If it is red, its page says why. Better Bound checks the signature, saves your file and your points in the repository, and this site updates a few minutes later.</li></ol>
      <p>If it is turned away, a comment says why. Push a fix to the same branch and it is checked again.</p>
      ${queueLine(site)}
      <p>What you submit is public, and it comes in under the repository's license, the AGPL version 3. <a href="${gh("blob/main/CONTRIBUTING.md#license")}">What that means</a></p></div></section>
  </div>` };
}
