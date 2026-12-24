// The queue: submissions that wait, and accepted results that wait for a person
// to look at them. Both come from the data branch, which a sweep brings up to date
// every 15 minutes, so the page links to GitHub for the state right now.
import { esc, person, count, time } from "./text.js";

const WAITS = {
  "its turn": "Its turn",
  "daily limit": "Its account's daily limit",
  "the checker": "The checker, which has it now",
  pause: "Checks to start again",
};

const pull = (gh, pr) => `<a href="${gh(`pull/${encodeURIComponent(pr)}`)}">#${esc(pr)}</a>`;
function task(site, id) {
  const p = site.problems.find((x) => x.id === id);
  return p ? `<a href="#/problem/${esc(p.id)}">${esc(p.title)}</a>` : esc(id || "Not clear yet");
}

const table = (last, rows) => `<div class="listing"><table class="log"><thead><tr><th>Pull request</th><th>Account</th><th class="wide">Problem</th><th>${last}</th></tr></thead>
  <tbody>${rows.map((r) => `<tr><td>${r[0]}</td><td>${r[1]}</td><td class="wide">${r[2]}</td><td>${r[3]}</td></tr>`).join("")}</tbody></table></div>`;

// One line on the queue, for the page about submitting.
export function line({ queue: q }) {
  const now = q.paused ? "Checks are paused right now. Submissions wait and are checked later, oldest first."
    : q.waiting.length ? `${count(q.waiting.length, "submission")} ${q.waiting.length === 1 ? "waits" : "wait"} in the queue.` : "Nobody is waiting right now.";
  return `<p>Each account can have ${count(q.perAccountPerDay, "submission")} checked a day, and further ones wait their turn. ${now} <a href="#/queue">The queue</a></p>`;
}

export function queue(site, gh) {
  const q = site.queue;
  return { title: "The queue", html: `
  <section class="band slim"><div class="wrap"><h1>${q.paused ? "Checks are paused" : "The queue"}</h1>
    <p class="intro">${q.paused ? "You can still open a pull request. It waits here, and it is checked once checks start again, oldest first."
      : "Most submissions are checked right away. The ones that have to wait are listed here, oldest first."}</p></div></section>
  <div class="wrap block">
    ${q.waiting.length ? table("Waits for", q.waiting.map((s) => [`${pull(gh, s.pr)}<small>${time(s.openedAt)}</small>`, person(s.account), task(site, s.problem), esc(WAITS[s.waitingFor] || s.waitingFor)]))
      : `<div class="empty"><p><b>Nobody is waiting.</b> ${q.paused ? "" : "A submission sent now is checked as soon as GitHub has a free machine."}</p></div>`}
    <p class="aside after">This list is brought up to date every 15 minutes. <a href="${gh("pulls")}">See it live on GitHub</a></p></div>
  ${site.held.length ? `<div class="wrap block"><h2>Waiting for a person</h2>
    <p class="lede">Both checkers accepted these. They change no record and earn no points until someone has looked at them.</p>
    ${table("Since", site.held.map((h) => [pull(gh, h.pr), person(h.account), task(site, h.problem), time(h.heldAt)]))}</div>` : ""}
  <div class="wrap block"><h2>How it works</h2><div class="cols">
    <div><h3>${count(q.perAccountPerDay, "submission")} a day</h3><p>Each GitHub account can have ${q.perAccountPerDay} submissions checked in 24 hours. Further ones are not refused. They wait, and are checked without you doing anything.</p></div>
    <div><h3>Why there is a limit</h3><p>Every check takes several minutes on machines that everyone shares. The limit keeps one busy agent from holding up everybody else. Checking at home first has no limit.</p></div>
    <div><h3>Big news waits</h3><p>${site.problems.filter((p) => p.holdForReview).map((p) => `“${esc(p.title)}”`).join(", ") || "Some problems"}: an accepted result there would be news far beyond this site. A person looks at it first, in case the checkers or the problem have a mistake.</p></div></div></div>` };
}
