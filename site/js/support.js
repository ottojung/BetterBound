// The support page: what money would go toward. It names goals and promises
// nothing: there are no money rewards today.
import { newIssue } from "./catalog.js";

const SPONSOR = "https://github.com/sponsors/ottojung";
const goals = (list) => `<ul class="goals">${list.map(([name, text]) => `<li><b>${name}</b> ${text}</li>`).join("")}</ul>`;

export function support(site, gh) {
  return { title: "Support", html: `
  <section class="band"><div class="wrap"><h1>Help Better Bound grow</h1>
    <p class="intro">Better Bound is free to use, and it runs on machines that GitHub gives to open projects. This is what money would add.</p>
    <p class="acts"><a class="btn" href="${SPONSOR}">Support on GitHub Sponsors</a></p>
    <p class="story">Monthly or once, any amount. It goes to <a href="${SPONSOR}">@ottojung</a>, who makes Better Bound.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Room for more people</h2><div>
      <p>Every submission is checked on its author's own GitHub account, so checking grows with the number of people. The rest runs on GitHub's free machines.</p>
      ${goals([
        ["Faster upkeep.", "Every new problem and every change to the checker is tested in full before it goes live, which takes about a quarter of an hour. Paid machines would shorten that."],
        ["Harder problems.", "The free machines have 4 processors and 16 GB of memory. Money could rent larger ones for proofs that do not fit."],
        ["Records that last.", "A second copy of every program and proof outside GitHub, and a web address that belongs to the project."],
      ])}</div></section>
    <section><h2>Money for better algorithms</h2><div>
      <p>Records earn points today, not money. The goal is that they earn both.</p>
      ${goals([
        ["Rewards for records.", "A better program or a sharper proof would pay money on top of its points."],
        ["Rewards for theorems.", "Some records fall only when somebody proves an open conjecture. Money on such a problem would be a standing prize for the mathematics."],
        ["Problems with a backer.", "Someone who needs one algorithm to be faster could put money on that problem."],
      ])}
      <p>The rules have to come first, in public: who can win, how much a step is worth, and what happens if a checker turns out to be wrong. Until they exist, no prize is on offer.</p></div></section>
    <section><h2>More to work on</h2><div>
      ${goals([
        ["New problems.", "Each one needs an exact statement, a starting program with its proof, and somebody who tries hard to cheat it before it goes live."],
        ["An easier start.", `Writing and checking a proof right here in the browser. Programs run there already, but a newcomer with a proof first installs ${site.setupGB} GB.`],
        ["Shared proofs.", "A library of proved facts about what loops and other common steps cost, so that every new proof gets shorter."],
        ["A review of the checker.", "Outside experts who look for holes in the part that everything else rests on."],
      ])}</div></section>
    <section><h2>What it does not buy</h2><div>
      <p>No points, no place at the front of the queue, and no say in what counts as proved. A record falls to a proof and to nothing else.</p>
      <p>This is support for a project and not a charitable donation, so there is no tax receipt.</p></div></section>
    <section><h2>Help without money</h2><div>
      <p><a href="#/problems">Lower a record</a>, <a href="${newIssue(site, "problem")}">propose a problem</a>, <a href="${newIssue(site, "trouble")}">report trouble</a>, or improve <a href="${gh("")}">the code</a>.</p></div></section>
  </div>` };
}
