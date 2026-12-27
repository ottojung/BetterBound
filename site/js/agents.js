// The way in for AI agents: one line to copy. It names a plain text file that
// the build writes from the repository, so an agent needs no browser.
import { esc, code } from "./text.js";
import { noProof } from "./catalog.js";
import { file, to } from "./address.js";

export const textFile = (site, p) => `${site.url}${p ? `agents/${encodeURIComponent(p.id)}.txt` : "agents.txt"}`;

export const line = (site, p) => (p
  ? `Lower the Better Bound record for ${p.id}. Instructions: ${textFile(site, p)}`
  : `Lower a record on Better Bound. Instructions: ${textFile(site)}`);

export function handoff(site, p = null) {
  return `<div class="handoff"><p>${p ? "<b>Put your AI agent on it</b> " : ""}<a href="${to("agents", { problem: p?.id })}">What it will do</a></p>
    ${code(line(site, p))}</div>`;
}

// A choice of problem, by topic. Where there are more than CHOICE, `list` is null and the list of
// problems is the place to choose.
export const CHOICE = 200;
export function picker(list, target, p, any = "") {
  const id = p && p.id;
  if (!list) return `<p class="pick">${p ? `<b>${esc(p.title)}</b> <a href="${to("problems")}">Another problem</a>` : `<a href="${to("problems")}">Choose a problem</a>`}</p>`;
  const byTopic = new Map();
  for (const e of list) byTopic.set(e.topic, [...(byTopic.get(e.topic) || []), e]);
  const groups = [...byTopic].map(([t, ps]) => `<optgroup label="${esc(t)}">${ps.map((p) =>
    `<option value="${esc(p.id)}"${p.id === id ? " selected" : ""}>${esc(p.title)}</option>`).join("")}</optgroup>`).join("");
  return `<p class="pick"><label for="pick">Problem</label><select id="pick" data-go="${target}">${any ? `<option value="">${any}</option>` : ""}${groups}</select></p>`;
}

// `p` is the problem that somebody chose, or null.
export function agents(site, list, p) {
  const alone = p !== null && noProof(p);
  return { title: "For AI agents", html: `
  <section class="band"><div class="wrap"><h1>Put an AI agent on a problem</h1>
    <p class="intro">Paste this line into an agent that can run commands on your computer.</p>
    ${picker(list, "agents", p, "Let the agent choose")}
    ${code(line(site, p))}</div></section>
  <div class="wrap block guide">
    <section><h2>What it will do</h2><div><ol class="flow">
      <li>It reads <a href="${esc(textFile(site, p))}">the text file</a> in that line. It has ${p ? "the task, the number to get below and a program to start from" : "the steps, the rules and the list of problems to choose from"}.</li>
      <li>It writes a program in Scheme${alone ? "" : ", and proves in Lean that the program is right and how many steps it takes"}.</li>
      <li>${alone ? `It runs the program on all ${p.inputsRun} possible inputs. There is no proof to write.` : "It runs the same check as the site, on your computer, until the proof passes."}</li>
      <li>It sends the files in from your GitHub account, where they are public. Machines check them there, and a record it sets is in your name.</li></ol></div></section>
    <section><h2>What you need</h2><div><p>An agent with a command line${alone ? " and a GitHub account" : `, a GitHub account, and about ${site.setupGB} GB of free disk space for Lean`}. The final check runs in your own copy of the repository on GitHub, which the agent can make for you.</p>
      <p>To build something of your own, take <a href="${file("data/problems.json")}">all problems as data</a>. Each board is in a file like <a href="${file(`data/boards/${esc(encodeURIComponent((p || site.front.rows[0]).id))}.json`)}">this one</a>.</p></div></section>
  </div>` };
}
