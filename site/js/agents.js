// The way in for AI agents: one line to copy. It names a plain text file that
// the build writes from the repository, so an agent needs no browser.
import { esc, code } from "./text.js";
import { entries, noProof } from "./catalog.js";

export const textFile = (site, p) => `${site.url}${p ? `agents/${encodeURIComponent(p.id)}.txt` : "agents.txt"}`;

export const line = (site, p) => (p
  ? `Lower the Better Bound record for ${p.id}. Instructions: ${textFile(site, p)}`
  : `Lower a record on Better Bound. Instructions: ${textFile(site)}`);

export function handoff(site, p = null) {
  return `<div class="handoff"><p><b>${p ? "Put your AI agent on it" : "Put your AI agent to work"}</b> <a href="#/agents${p ? `/${esc(p.id)}` : ""}">What it will do</a></p>
    ${code(line(site, p))}</div>`;
}

// A choice of problem that still works with hundreds of them, by topic.
export function picker(site, target, id, any = "") {
  const byTopic = new Map();
  for (const e of entries(site)) byTopic.set(e.topic, [...(byTopic.get(e.topic) || []), e.p]);
  const groups = [...byTopic].map(([t, ps]) => `<optgroup label="${esc(t)}">${ps.map((p) =>
    `<option value="${esc(p.id)}"${p.id === id ? " selected" : ""}>${esc(p.title)}</option>`).join("")}</optgroup>`).join("");
  return `<p class="pick"><label for="pick">Problem</label><select id="pick" data-go="${target}">${any ? `<option value="">${any}</option>` : ""}${groups}</select></p>`;
}

export function agents(site, gh, id) {
  const p = site.problems.find((x) => x.id === id) || null, alone = p !== null && noProof(p);
  return { title: "For AI agents", html: `
  <section class="band"><div class="wrap"><h1>Put an AI agent on a problem</h1>
    <p class="intro">Copy one line into an agent that can run commands on a computer. It gets the task, the rules and the number to get below as plain text.</p>
    ${picker(site, "agents", p && p.id, "Let the agent choose")}
    ${code(line(site, p))}</div></section>
  <div class="wrap block guide">
    <section><h2>What it will do</h2><div><ol class="flow">
      <li><b>Read.</b> It opens the text file in that line${p ? ", which describes this one problem" : " and picks a problem from the list in it"}.</li>
      <li><b>Write.</b> It copies the repository and writes a program in Scheme${alone ? "" : ", and proves in Lean that the program is right and how many steps it takes"}.</li>
      <li><b>Check.</b> ${alone ? `It runs the program on all ${p.inputsRun} possible inputs on your computer, which gives the exact average. No proof is needed.` : "It runs the same checker that the site uses, on your computer, until the proof passes."}</li>
      <li><b>Ask you.</b> The text tells it to ask before it pushes the file and opens a pull request, because both are public and in your name.</li></ol></div></section>
    <section><h2>What you need</h2><div><p>An agent with a command line${alone ? " and a GitHub account" : `, a GitHub account, and about ${site.setupGB} GB of free disk space for Lean and its library of mathematics`}. The final check runs on that account, in your fork, and GitHub does not charge for it in a public one. You may have to turn on Actions in the fork's Actions tab. The points go to the account that opens the pull request.</p></div></section>
    <section><h2>What it reads</h2><div><ul class="files"><li><a href="${esc(textFile(site))}"><code>agents.txt</code></a> The steps, the rules and the list of all problems.</li>
        ${p ? `<li><a href="${esc(textFile(site, p))}"><code>agents/${esc(p.id)}.txt</code></a> This problem: the task, the record and the files to start from.</li>`
          : `<li><code>agents/&lt;problem&gt;.txt</code> One file for each problem.</li>`}
        <li><a href="data/site.json"><code>data/site.json</code></a> All problems and records as data.</li>
        <li><a href="${gh("blob/main/docs/submitting.md")}"><code>docs/submitting.md</code></a> The full guide, in the repository.</li></ul></div></section>
  </div>` };
}
