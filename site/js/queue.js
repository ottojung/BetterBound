// The queue: submissions that wait to be recorded. The check itself runs in each
// contributor's own fork. The list comes from the data branch, which a sweep brings
// up to date about every 15 minutes, so the page links to GitHub for the state now.
import { esc, person, count, time } from "./text.js";

const WAITS = {
  "its turn": "Its turn",
  "daily limit": "Its account's daily limit",
  "the checker": "Recording, which has it now",
  "their check": "The check in its own fork",
  pause: "The end of the pause",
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
  const now = q.paused ? "Recording is paused right now. Submissions wait and are recorded later, oldest first."
    : q.waiting.length ? `${count(q.waiting.length, "submission")} ${q.waiting.length === 1 ? "waits" : "wait"} in the queue.` : "Nobody is waiting right now.";
  return `<p>Better Bound takes ${count(q.perAccountPerDay, "submission")} a day from each account, and further ones wait their turn. ${now} <a href="#/queue">The queue</a></p>`;
}

export function queue(site, gh) {
  const q = site.queue;
  return { title: "The queue", html: `
  <section class="band slim"><div class="wrap"><h1>${q.paused ? "Recording is paused" : "The queue"}</h1>
    <p class="intro">${q.paused ? "You can still open a pull request. It waits here, and it is recorded once recording starts again, oldest first."
      : "Most submissions are recorded right away. The ones that have to wait are listed here, oldest first."}</p></div></section>
  <div class="wrap block">
    ${q.waiting.length ? table("Waits for", q.waiting.map((s) => [`${pull(gh, s.pr)}<small>${time(s.openedAt)}</small>`, person(s.account), task(site, s.problem), esc(WAITS[s.waitingFor] || s.waitingFor)]))
      : `<div class="empty"><p><b>Nobody is waiting.</b> ${q.paused ? "" : "A submission that has passed its check is recorded as soon as GitHub has a free machine."}</p></div>`}
    <p class="aside after"><a href="${gh("pulls")}">All open pull requests on GitHub</a></p></div>
  <div class="wrap block"><h2>How it works</h2><div class="cols">
    <div><h3>${count(q.perAccountPerDay, "submission")} a day</h3><p>Better Bound takes ${q.perAccountPerDay} submissions from each GitHub account in 24 hours. Further ones are not refused. They wait, and are recorded without you doing anything.</p></div>
    <div><h3>Why there is a limit</h3><p>Checks run on your own GitHub account, but every result is recorded here, on machines that everyone shares. The limit keeps one busy agent from holding up everybody else. Checking at home or in your fork has no such limit.</p></div>
    <div><h3>Too early?</h3><p>A pull request opened before the check in its fork has finished waits here too. It is looked at again about every 15 minutes.</p></div></div></div></div>` };
}
