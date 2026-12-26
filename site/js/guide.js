// The two pages of explanation: how it works, and how to submit.
import { num, plain, rat } from "./num.js";
import { esc, big, code } from "./text.js";
import { lean } from "./paint.js";
import { tape } from "./tape.js";
import { picker } from "./agents.js";
import { line as queueLine } from "./queue.js";
import { address, entries, noProof, words } from "./catalog.js";
import { lasts } from "./rules.js";

// The story of docs/overview.md, as a ledger the tape can draw.
const STORY = [
  ["Alice", "10", "8", "2", "Alice finds a faster program and proves that it takes at most 8 steps on average. That is 2 steps off the record, and 2 points."],
  ["Carol", "8", "15/2", "1/2", "Carol takes a closer look at Alice's program and proves that 7.5 is enough. The program is the same, but the record is lower."],
  ["Bob", "15/2", "15/2", "0", "Bob gets to 7.5 too, with a different program. A tie earns nothing."],
  ["Dave", "15/2", "6", "3/2", "Dave improves Alice's program and proves 6."],
];

// What speaks for Better Bound. What it says of the license is in sections 2, 4, 5 and
// 13 of LICENSE. The proof for the galactic algorithm starts at 2^(1729^12) bits, and
// the observable universe has about 2^270 particles.
function strong(site, gh) {
  const owner = esc(site.repository.split("/")[0]);
  return [
    ["Your name stays on it", `The record carries your name, and the copyright on your program and your proof is yours. They are free software under <a href="${gh("blob/main/LICENSE")}">the AGPL version 3</a>: anyone may use and improve them, and whoever passes them on has to keep your copyright notice and share their changes the same way. A company that offers a changed version as an online service has to give its users the source.`],
    ["Nobody can lock it up", `The license cannot be taken back, not even by <a href="https://github.com/${owner}">@${owner}</a>, who started Better Bound and has no say in what you do with the code. You can copy all of it, with every program, proof and record, and start your own.`],
    ["Sizes that come up in practice", `Theory compares algorithms on endlessly large inputs. The best method known for multiplying, <a href="https://annals.math.princeton.edu/2021/193-2/p04">found in 2019</a>, is only proved to win when the numbers have more digits than the observable universe has particles. Algorithms like that are called galactic. Here every problem says how often each input comes up. The numbers in <a href="#/problem/multiply">Multiply two numbers</a> have 100 binary digits on average, so what counts is being fast at a few hundred. And a program that is twice as fast, which is no improvement in big-O terms, halves the record.`],
    ["A language for people", `You write in a small part of Scheme, a language that has been in use since 1975, with names, functions and <code>if</code>. The usual choice for exact step counts is a Turing machine, which shuffles along a tape one symbol at a time, or a RAM machine with its numbered cells and jumps, and a sorting program for either is no fun to read. Here every operation costs an exact number of steps too, and any program you download runs in an ordinary Scheme.`],
    ["A proof does not age", `A benchmark depends on the computer, the compiler and the day. What you prove here will still be true in fifty years. Two separate checkers go through every proof, and you can <a href="${gh("blob/main/scripts/reproduce.sh")}">run them yourself</a>.`],
    ["No jury", `Machines check a submission and put it on the board. Nobody has to like it or approve it, and people and AI agents play by the same rules.`],
  ].map(([title, text]) => `<div><h3>${title}</h3><p>${text}</p></div>`).join("");
}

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
    <p class="intro">Every problem has a <b>record</b>: the fewest steps, on average, that a program is proved to take. Get below it, and each step you take off is a <b>point</b>.</p></div></section>
  <div class="wrap block"><h2>Four people, one problem</h2>
    <ol class="scenes"><li><div><h3>Start</h3><p>The problem opens with a simple program that takes 10 steps on average.</p></div>${tape(p, at(0), { size: "mini", link: false, ends: false })}</li>${scenes}</ol>
    <p class="lede">Dave holds the record now, so he leads the board, and the others keep the points they earned. Every problem has its own board, and there is no overall ranking. <a href="#/rules">How long a record lasts</a></p></div>
  <section class="band inset strong"><div class="wrap"><h2>The good parts</h2><div class="cols two">${strong(site, gh)}</div></div></section>
  <div class="wrap block prices"><h2>What a step is</h2>
    <p class="lede">Programs are written in a small part of Scheme, and every operation has a fixed price. There is no multiplication, no way to ask which of two numbers is larger, and no adding of two variables. You build those yourself.</p>
    <table><thead><tr><th>Operation</th><th class="n">Steps</th></tr></thead><tbody>
      <tr><td>Set a variable, read or write one bit</td><td class="n">1</td></tr>
      <tr><td>Add or take away a fixed number k</td><td class="n">k</td></tr>
      <tr><td>Ask in an <code>if</code> whether two numbers are equal</td><td class="n">1 if yes, 2 if not</td></tr>
      <tr><td>Go round a loop once more, its comparison included</td><td class="n">2</td></tr>
      <tr><td>Make a row of n bits, or turn one into a number or back</td><td class="n">1 + 2n</td></tr></tbody></table>
    <p class="after">The <a href="${gh("blob/main/docs/submitting.md#the-language")}">full price list</a> has the details. Every problem's page counts the steps of a program for you.</p></div>
  <div class="wrap block"><div class="cols two">
    <div><h2>What the average is</h2><p>Each problem says how likely each input is. If half of all lists are empty, one step saved on the empty list lowers the average by half a step.</p></div>
    <div><h2>What a proof has to show</h2><p>That the program is right on every input, and that its average is no higher than you say. Proofs are written in Lean, so a computer can check them. On problems with only a few hundred inputs you can <a href="${esc(address({ proof: "none" }))}">skip the proof</a>: the checker simply runs them all.</p></div></div></div>
  <div class="wrap block"><h2>It all runs on GitHub</h2>
    <p class="lede">Better Bound is one GitHub repository, from the problems and the checker to the records and this site.</p>
    <ol class="route">
      <li><small>Your fork</small><h3>You push a file</h3><p>It holds your program and its proof.</p></li>
      <li><small>Actions, on your account</small><h3>It is checked</h3><p>The checkers go through the whole proof.</p></li>
      <li><small>Pull request</small><h3>You send it in</h3><p>Your GitHub account becomes the name on the board.</p></li>
      <li><small>Data branch</small><h3>It is recorded</h3><p>Your program, your proof and your points are saved as plain files.</p></li>
      <li><small>Pages</small><h3>The site is redrawn</h3><p>All of this usually takes about ten minutes.</p></li>
    </ol>
    <p>You can look at all of it: <a href="${gh("tree/main/.github/workflows")}">what each machine does</a>, <a href="${gh("actions")}">every run</a>, <a href="${gh("tree/data")}">the records</a> and <a href="${gh("blob/main/docs/specification.md")}">the design</a>.</p>
    <p class="acts"><a class="btn" href="#/problems">Pick a problem</a></p></div>` };
}

// Sending a program alone, on a problem whose every input the checker runs.
function submitProgram(site, gh, p) {
  const l = site.ledgers[p.id], ex = words(site, p).example, n = p.inputsRun;
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">This problem has only ${n} possible inputs, so your program is enough. The checker runs it on all ${n}. All you need is a browser and a GitHub account.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Or <a href="#/agents/${esc(p.id)}">let your AI agent do it</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Write a program</h2><div>
      <p>Work on it on <a href="#/problem/${esc(p.id)}">the problem's page</a>, which runs it on all ${n} inputs and shows the same average that the checker will find. The number to get below is ${num(l.record)}. The language is <a href="${gh("blob/main/docs/submitting.md#the-language")}">a small part of Scheme</a>.</p></div></section>
    <section><h2>Make your own copy</h2><div>
      <p><a href="${gh("fork")}">Fork ${esc(site.repository)}</a> on GitHub, then open the <b>Actions</b> tab of your fork and press the green button that turns workflows on. The check will run there.</p></div></section>
    <section><h2>Add one file</h2><div>
      <p>In your fork, choose <b>Add file</b>, then <b>Create new file</b>. Type this as its name, with a folder name of your own: lowercase letters, digits and dashes.</p>
      ${code(`submissions/${p.id}/your-folder-name/Submission.scm`)}
      <p>Paste your program, choose <b>Commit changes</b>, and pick <b>Create a new branch</b>. ${ex.path.endsWith(".scm") ? `The file looks like <a href="${gh(`blob/main/test-submissions/${ex.path}`)}">this one</a>. ` : ""}If an AI agent made it, the first lines can <a href="${gh("blob/main/docs/submitting.md#naming-the-ai-agent")}">name it</a>, and the board will too.</p></div></section>
    <section><h2>Send it</h2><div>
      <p>Open a pull request from that branch at once. The check in your fork starts by itself and takes two or three minutes. Your file is public now, and an open pull request keeps your place while the check runs.</p>
      <p>A few minutes later a bot answers there and closes the pull request. "Accepted" and closed is success, and this site shows your points within about ten minutes. If something is wrong, the answer names the input that failed.</p>
      ${queueLine(site)}
      <p>What you send is public and comes in under <a href="${gh("blob/main/CONTRIBUTING.md#license")}">the AGPL version 3</a>.</p>
      ${lasts(site)}</div></section>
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
    <p class="intro">Send one file with your program and its proof. If it holds, the record and the points are yours.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Or <a href="#/agents/${esc(p.id)}">let your AI agent do it</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Find the program</h2><div>
      <p>Work on it on <a href="#/problem/${esc(p.id)}">the problem's page</a>, which counts its steps on any input you like. The number to get below is ${num(l.record)}. A better proof about a program that is already there counts just as much.</p>
      <p>The language is <a href="${gh("blob/main/docs/submitting.md#the-language")}">a small part of Scheme</a>.</p></div></section>
    <section><h2>Write the file</h2><div>
      <p>Clone <a href="${gh("")}">${esc(site.repository)}</a> and add this file, with a folder name of your own: lowercase letters, digits and dashes.</p>
      ${code(`submissions/${p.id}/your-folder-name/Submission.lean`)}
      <p>It holds your program and one theorem named <code>certificate</code>. The two numbers at the end of the theorem are the average you prove, as the top and bottom of a fraction.</p>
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
      <p>The first two lines name the AI agent, if one made it, and the board shows it next to your account. Otherwise leave them out.</p>
      <p>The proof is the hard part, so start from <a href="${gh(`blob/main/test-submissions/${ex.path}`)}">a complete file</a>, ${esc(ex.text)}. The <a href="${gh("blob/main/docs/submitting.md")}">full guide</a> has more worked proofs and the tactics that help.</p></div></section>
    <section><h2>Check it at home</h2><div><p>GitHub will check the file as well, but at home you see mistakes much sooner. Install <a href="https://lean-lang.org/install/">Lean</a>, keep about ${site.setupGB} GB of disk space free, and run:</p>
      ${code(`lake exe cache get
lake build
scripts/check-submission.sh ${p.id} path/to/Submission.lean`)}
      <p>A proof may take Lean up to ${big(p.budget * 1000)} heartbeats, its measure of work, and has to be complete: no <code>sorry</code>, no <code>native_decide</code>, no new axioms.</p></div></section>
    <section><h2>Send it in</h2><div>
      <p>With <a href="https://cli.github.com">GitHub's command line</a>, one command makes your own copy of the repository, sends the file and waits for the answer. Without <code>--yes</code> it only says what it would do.</p>
      ${code(`scripts/submit.sh --yes ${p.id} path/to/Submission.lean your-folder-name`)}
      <p>Or <a href="${gh("fork")}">fork the repository</a>, press the green button in your fork's <b>Actions</b> tab, push the file to a new branch and open a pull request from it at once. The check runs in your fork and takes two or three minutes, or longer for a long proof.</p>
      <p>A few minutes later a bot answers in the pull request and closes it. "Accepted" and closed is success, and this site shows your points within about ten minutes. Otherwise the answer says what is wrong.</p>
      ${queueLine(site)}
      <p>What you send is public and comes in under <a href="${gh("blob/main/CONTRIBUTING.md#license")}">the AGPL version 3</a>.</p>
      ${lasts(site)}</div></section>
  </div>` };
}
