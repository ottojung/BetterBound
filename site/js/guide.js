// The two pages of explanation: how it works, and how to submit.
import { num, plain, rat, lowest } from "./num.js";
import { esc, big, code } from "./text.js";
import { lean, scheme } from "./paint.js";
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

// What speaks for Better Bound, each with a reason of its own. The two about the
// license stand first and last. What they say of it is in sections 2, 4, 5 and 13 of
// LICENSE. The proof for the galactic algorithm starts at 2^(1729^12) bits, and the
// observable universe has about 2^270 particles.
const LOOP = `(define (insert-all xs i)
  (if (< i (vector-length xs))
      (begin
        (insert xs i (vector-ref xs i))
        (insert-all xs (+ i 1)))
      xs))`;
function strong(site, gh) {
  const owner = esc(site.repository.split("/")[0]);
  return [
    ["Your name stays on it", `<p>Your GitHub name goes on the board with your record, and it stays there when somebody beats it. The program and the proof stay yours. Others may build on your work, and <a href="${gh("blob/main/LICENSE")}">the license</a>, the AGPL version 3, makes them keep your copyright notice on it.</p>`],
    ["No jury", `<p>If your proof holds and your number is lower, the record is yours. Machines check it and put it on the board, and nobody has to like it or approve it. A student, a professor and an AI agent all play by the same rules.</p>`],
    ["Programs you can read and run", `<p>You write in a small part of Scheme, a language that people can read. This is the main loop of an insertion sort:</p>
      <pre><code>${scheme(LOOP)}</code></pre>
      <p>It is a real language: download any program here and run it on your own computer, in any standard Scheme. A Turing machine or a RAM machine would need a simulator first. The language is so small that programs also run right on this site, and <a href="${gh("blob/main/scripts/scheme.py")}">a whole interpreter</a> takes less than 50 lines of Python.</p>`],
    ["Fast at ordinary sizes", `<p>Make the best program twice as fast, and you halve the record. In big-O terms nothing would have changed.</p>
      <p>Big-O looks at endlessly large inputs. The best method for multiplying by that measure, <a href="https://annals.math.princeton.edu/2021/193-2/p04">found in 2019</a>, is only proved to win when the numbers have more digits than the observable universe has particles. Such algorithms are called galactic.</p>
      <p>Here every problem says how often each input comes up, and the average decides. In <a href="#/problem/multiply">Multiply two numbers</a>, being fast at a few hundred binary digits is what counts.</p>`],
    ["A proof does not age", `<p>A benchmark changes with the computer, the compiler and the day. What you prove here will still be true in fifty years. Two separate checkers go through every proof, and you can <a href="${gh("blob/main/scripts/reproduce.sh")}">run them yourself</a>.</p>`],
    ["Nobody can lock it up", `<p>You can copy all of Better Bound, with every program, proof and record, and run your own. <a href="https://github.com/${owner}">@${owner}</a>, who started it, cannot take that back and has no say in what you do with the code. And no company can turn it into a closed product.</p>`],
  ].map(([title, text]) => `<div><h3>${title}</h3>${text}</div>`).join("");
}

// The language on one page. Everything here is in BetterBound/Language.lean, and
// scripts/site/test.mjs runs the examples.
const FIRST = `; is there a #t at place i or after it?
(define (scan bits i)
  (if (= i (vector-length bits))
      #f
      (if (vector-ref bits i)
          #t
          (scan bits (+ i 1)))))

(define (contains-one bits)
  (scan bits 0))`;
const PRICES = [
  ["5  #t  #f", "A number, #t or #f in the program", "0"],
  ["x", "A name, each time it is read", "1"],
  ["(if test a b)  (if test a)", "a if the test gives anything but #f, and b if it gives #f", "1"],
  ["(+ a b)  (- a b)  (= a b)  (< a b)", "Whole numbers of any size, also below 0", "1 + digits"],
  ["(vector-ref v i)  (vector-set! v i x)  (vector-length v)", "Read a cell, change a cell, count the cells. The first cell is 0", "1"],
  ["(vector a b ...)  (make-vector n x)", "A new vector. Its cells hold anything, also other vectors", "1 + cells"],
  ["(number->vector n)  (vector->number v)", "The binary digits of a number as #t and #f, the lowest first, and back", "1 + cells"],
  ["(let* ((x a) (y b)) ...)", "Give values a name", "0"],
  ["(begin a b ...)", "One thing after another", "0"],
  ["(f a b ...)", "Call your own procedure. What it does has its own steps", "0"],
  ["", "Using the value of an expression inside an operation, a call or the test of an if", "1"],
];
// An expression, the values of its names, what to say about them, and its steps.
export const EXAMPLES = [
  ["(= 1 0)", {}, "", "1"],
  ["(= 1 x)", { x: 1 }, "for x = 1", "2"],
  ["(= 1 (+ 0 x))", { x: 1 }, "for x = 1", "4"],
  ["(+ i 1)", { i: 1 }, "for i = 1", "3"],
  ["(+ i 1)", { i: 1000 }, "for i = 1,000", "11"],
  ["(if x 5 6)", { x: true }, "", "2"],
  ["(foo x y 5)", { x: 1, y: 1 }, "", "2 + foo"],
];
const table = (head, rows) => `<table><thead><tr><th>${head}</th><th class="n">Steps</th></tr></thead><tbody>${rows.join("")}</tbody></table>`;
const pieces = (text) => text.split("  ").map((x) => `<code>${scheme(x)}</code>`).join(" ");

const language = (gh) => `<div class="wrap block prices" id="language"><h2>The language</h2>
    <p class="lede">You write in a small part of Scheme. A program is one or more procedures. The last one gets the problem's inputs, and what it gives back is the answer. This one says whether a vector contains #t:</p>
    ${code(FIRST, scheme)}
    <p>This is all there is, with its steps:</p>
    ${table("What you can write", PRICES.map(([text, about, steps]) => `<tr><td>${text ? `${pieces(text)}<small>${about}</small>` : about}</td><td class="n">${steps}</td></tr>`))}
    <div class="cols two"><div><h3>Long numbers</h3><p>The digits are the binary digits of a number after its first. <code>+</code> and <code>-</code> go by the longest of the two numbers and the result. <code>=</code> and <code>&lt;</code> go by the shorter number, so comparing with 0 or 1 takes no digits.</p></div>
      <div><h3>Loops</h3><p>A loop is a procedure that calls itself as its last step. Apart from that, a procedure calls only those above it. A name keeps its value: there is no <code>set!</code>.</p></div>
      <div><h3>Changing a vector</h3><p><code>vector-set!</code> and an <code>if</code> with one branch give no value. Nothing inside an operation or a call may change a vector: do that first and give the value a name with <code>let*</code>.</p></div>
      <div><h3>Length</h3><p>A program has at most 1,000 words. Every name, number and operation is a word, and a number counts one word for each of its binary digits.</p></div></div>
    <h3>A few examples</h3>
    ${table("Expression", EXAMPLES.map(([text, , when, steps]) => `<tr><td><code>${scheme(text)}</code>${when ? ` ${when}` : ""}</td><td class="n">${steps}</td></tr>`))}
    <p class="after">Every problem's page counts the steps of a program for you. The exact definition is <a href="${gh("blob/main/BetterBound/Language.lean")}">about 150 lines of Lean</a>.</p></div>`;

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
  <section class="band inset strong"><div class="wrap"><h2>Why Better Bound</h2><div class="cols two">${strong(site, gh)}</div></div></section>
  ${language(gh)}
  <div class="wrap block"><div class="cols two">
    <div><h2>What the average is</h2><p>Each problem says how likely each input is. If half of all lists are empty, one step saved on the empty list lowers the average by half a step.</p></div>
    <div><h2>What a proof has to show</h2><p>That the program is right on every input, and that its average is no higher than you say. Proofs are written in Lean, so a computer can check them. On problems with only a few hundred inputs there is <a href="${esc(address({ proof: "none" }))}">no proof to write</a>: Lean simply runs them all.</p></div></div></div>
  <div class="wrap block"><h2>It all runs on GitHub</h2>
    <p class="lede">Better Bound is one GitHub repository, from the problems and the checker to the records and this site.</p>
    <ol class="route">
      <li><small>Your fork</small><h3>You push two files</h3><p>Your program and its proof.</p></li>
      <li><small>Actions, on your account</small><h3>It is checked</h3><p>The checkers go through the whole proof.</p></li>
      <li><small>Pull request</small><h3>You send it in</h3><p>Your GitHub account becomes the name on the board.</p></li>
      <li><small>Data branch</small><h3>It is recorded</h3><p>Your program, your proof and your points are saved as plain files.</p></li>
      <li><small>Pages</small><h3>The site is redrawn</h3><p>All of this usually takes about ten minutes.</p></li>
    </ol>
    <p>You can look at all of it: <a href="${gh("tree/main/.github/workflows")}">what each machine does</a>, <a href="${gh("actions")}">every run</a>, <a href="${gh("tree/data")}">the records</a> and <a href="${gh("blob/main/docs/specification.md")}">the design</a>.</p>
    <p class="acts"><a class="btn" href="#/problems">Pick a problem</a></p></div>` };
}

// The two files of a submission, and where they go.
const FILES = (p, file) => `submissions/${p.id}/your-folder-name/${file}`;

// proof.lean, with the numbers of the bound. `parts` is what stands between the program and
// the end of the file.
const proofFile = (p, parts) => `import ${p.module}

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

${parts}

end Submission`;

// The same where Lean runs every input: only the average changes, so the page can write it.
export function proofFor(p, average) {
  const { n, d } = lowest(average), name = p.module.split(".").pop();
  return proofFile(p, `theorem certificate : Certified ${name}.problem program ${n} ${d} :=
  ${name}.everyInput.certify (by decide +kernel)`);
}

const AGENT = (gh) => `If an AI agent made the program, its first lines can <a href="${gh("blob/main/docs/submitting.md#naming-the-ai-agent")}">name it</a>, and the board will too.`;

// Sending a program on a problem whose every input Lean runs.
function submitProgram(site, gh, p) {
  const l = site.ledgers[p.id], n = p.inputsRun;
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">This problem has only ${n} possible inputs, so there is no proof to write: Lean runs your program on all ${n}. All you need is a browser and a GitHub account.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Or <a href="#/agents/${esc(p.id)}">let your AI agent do it</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Write a program</h2><div>
      <p>Work on it on <a href="#/problem/${esc(p.id)}">the problem's page</a>, which runs it on all ${n} inputs and shows the exact average. The number to get below is ${num(l.record)}. The language is <a href="#/how/language">a small part of Scheme</a>.</p></div></section>
    <section><h2>Make your own copy</h2><div>
      <p><a href="${gh("fork")}">Fork ${esc(site.repository)}</a> on GitHub, then open the <b>Actions</b> tab of your fork and press the green button that turns workflows on. The check will run there.</p></div></section>
    <section><h2>Add two files</h2><div>
      <p>In your fork, choose <b>Add file</b>, then <b>Create new file</b>. Type this as its name, with a folder name of your own: lowercase letters, digits and dashes.</p>
      ${code(FILES(p, "program.scm"))}
      <p>Paste your program, choose <b>Commit changes</b>, and pick <b>Create a new branch</b>. ${AGENT(gh)}</p>
      <p>Add a second file on the same branch, in the same folder:</p>
      ${code(FILES(p, "proof.lean"))}
      <p>It is always the same text, apart from the average. When a run on all ${n} inputs beats the record, the problem's page shows it with your number filled in. For the starting program it is:</p>
      ${code(proofFor(p, p.initialRecord), lean)}</div></section>
    <section><h2>Send it</h2><div>
      <p>Open a pull request from that branch at once. The check in your fork starts by itself and takes two or three minutes. Your files are public now, and an open pull request keeps your place while the check runs.</p>
      <p>A few minutes later a bot answers there and closes the pull request. "Accepted" and closed is success, and this site shows your points within about ten minutes. If something is wrong, the answer says what.</p>
      ${queueLine(site)}
      <p>What you send is public and comes in under <a href="${gh("blob/main/CONTRIBUTING.md#license")}">the AGPL version 3</a>.</p>
      ${lasts(site)}</div></section>
  </div>` };
}

export function submit(site, gh, id) {
  const p = site.problems.find((x) => x.id === id) || entries(site)[0].p;
  if (noProof(p)) return submitProgram(site, gh, p);
  const l = site.ledgers[p.id], { n, d } = rat(l.record);
  const below = d === 1n && n > 1n ? `${n - 1n} 1` : "NUM DEN", folder = `submissions/${p.id}/your-folder-name`;
  return { title: "Submit", html: `
  <section class="band"><div class="wrap"><h1>Beat a record</h1>
    <p class="intro">Send two files, your program and its proof. If the proof holds, the record and the points are yours.</p>
    ${picker(site, "submit", p.id)}
    <p class="story">Or <a href="#/agents/${esc(p.id)}">let your AI agent do it</a>.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Find the program</h2><div>
      <p>Work on it on <a href="#/problem/${esc(p.id)}">the problem's page</a>, which counts its steps on any input you like. The number to get below is ${num(l.record)}. A better proof about a program that is already there counts just as much.</p>
      <p>The language is <a href="#/how/language">a small part of Scheme</a>.</p></div></section>
    <section><h2>Write the two files</h2><div>
      <p>Clone <a href="${gh("")}">${esc(site.repository)}</a> and add two files, with a folder name of your own: lowercase letters, digits and dashes. The first is your program.</p>
      ${code(FILES(p, "program.scm"))}
      <p>${AGENT(gh)}</p>
      <p>The second is the proof.</p>
      ${code(FILES(p, "proof.lean"))}
      <p>It ends with a theorem named <code>certificate</code>. The two numbers at the end of its first line are the average you prove, as the top and bottom of any fraction.</p>
      ${code(proofFile(p, `-- your lemmas

theorem certificate : Certified ${p.module.split(".").pop()}.problem program ${below} := by
  ...`), lean)}
      <p>The proof is the hard part, so start from the starting program, which is proved already: <a href="${gh(`tree/main/test-submissions/${esc(p.id)}/reference`)}">its two files</a>. The <a href="${gh("blob/main/docs/submitting.md")}">full guide</a> goes through a whole proof and has the tactics that help.</p></div></section>
    <section><h2>Check it at home</h2><div><p>GitHub will check the files as well, but at home you see mistakes much sooner. Install <a href="https://lean-lang.org/install/">Lean</a>, keep about ${site.setupGB} GB of disk space free, and run:</p>
      ${code(`lake exe cache get
lake build
scripts/check-submission.sh ${p.id} ${folder}`)}
      <p>A proof may take Lean up to ${big(p.budget * 1000)} heartbeats, its measure of work, and has to be complete: no <code>sorry</code>, no <code>native_decide</code>, no new axioms.</p></div></section>
    <section><h2>Send it in</h2><div>
      <p>With <a href="https://cli.github.com">GitHub's command line</a>, one command makes your own copy of the repository, sends the files and waits for the answer. Without <code>--yes</code> it only says what it would do.</p>
      ${code(`scripts/submit.sh --yes ${p.id} ${folder}`)}
      <p>Or <a href="${gh("fork")}">fork the repository</a>, press the green button in your fork's <b>Actions</b> tab, push the files to a new branch and open a pull request from it at once. The check runs in your fork and takes a few minutes, or longer for a long proof.</p>
      <p>A few minutes later a bot answers in the pull request and closes it. "Accepted" and closed is success, and this site shows your points within about ten minutes. Otherwise the answer says what is wrong.</p>
      ${queueLine(site)}
      <p>What you send is public and comes in under <a href="${gh("blob/main/CONTRIBUTING.md#license")}">the AGPL version 3</a>.</p>
      ${lasts(site)}</div></section>
  </div>` };
}
