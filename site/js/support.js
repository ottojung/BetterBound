// The support page: what money would go toward. It names goals and promises
// nothing: there are no money rewards today.
import { newIssue } from "./catalog.js";

const SPONSOR = "https://github.com/sponsors/ottojung";
const goals = (list) => `<ul class="goals">${list.map((text) => `<li>${text}</li>`).join("")}</ul>`;

export function support(site, gh) {
  return { title: "Support", html: `
  <section class="band"><div class="wrap"><h1>Help Better Bound grow</h1>
    <p class="intro">Better Bound is free, and so are the machines it runs on. With some money behind it, it could do a lot more.</p>
    <p class="acts"><a class="btn" href="${SPONSOR}">Support on GitHub Sponsors</a></p>
    <p class="story">Any amount, once or every month. It goes to <a href="${SPONSOR}">@ottojung</a>, who makes Better Bound.</p></div></section>
  <div class="wrap block guide">
    <section><h2>Prizes</h2><div>
      <p>There is no prize money yet. With enough support, there could be:</p>
      ${goals([
        "money for every record that falls, on top of the points",
        "a standing prize for a theorem, on the records that will only fall when somebody proves an open conjecture",
        "prizes from people who need one particular algorithm to be faster and put money on that problem",
      ])}
      <p>Before any of that, there will be public rules on who wins and what a step is worth.</p></div></section>
    <section><h2>Better machines</h2><div>
      ${goals([
        "Machines with more than the free 4 processors and 16 GB of memory, for the proofs that need it.",
        "Shorter waits: testing a new problem now takes a quarter of an hour.",
        "A copy of every program and proof outside GitHub, and a web address of our own.",
      ])}</div></section>
    <section><h2>Easier proofs</h2><div>
      ${goals([
        `Proofs that you can write and check in the browser, as programs already are. Today you have to install ${site.setupGB} GB first.`,
        "A larger library of ready-made facts about what loops and other common steps cost.",
        "Paid time for people who write new problems, and for experts who try to fool the checker.",
      ])}</div></section>
    <section><h2>Before you give</h2><div>
      <p>Support is not a charitable donation, so there is no tax receipt. It does not buy points either.</p>
      <p>You can also help without money: <a href="#/problems">lower a record</a>, <a href="${newIssue(site, "problem")}">propose a problem</a> or improve <a href="${gh("")}">the code</a>.</p></div></section>
  </div>` };
}
