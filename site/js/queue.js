// The queue: submissions that wait to be recorded. The check itself runs in each
// contributor's own fork. The list comes from the data branch, which is brought up to date
// every few minutes, so the page links to GitHub for the state now.
import { esc, person, count, time } from "./text.js";

const WAITS = {
  "its turn": "Its turn",
  "a look at the others": "A look at the others for the same problem",
  "daily limit": "The daily limit",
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

// A line for the page about submitting, on the days when there is something to say.
export function line({ queue: q }) {
  const now = q.paused ? "Recording is paused right now. Submissions wait and are recorded later."
    : q.count ? `${count(q.count, "submission")} ${q.count === 1 ? "is" : "are"} waiting right now.` : "";
  return now && `<p>${now} <a href="#/queue">The queue</a></p>`;
}

export function queue(site, gh) {
  const q = site.queue;
  return { title: "The queue", html: `
  <section class="band slim"><div class="wrap"><h1>${q.paused ? "Recording is paused" : "The queue"}</h1>
    <p class="intro">${q.paused ? "Send yours anyway. It keeps its place here and is recorded when recording starts again."
      : "Most submissions are recorded within ten minutes. Some have to wait their turn."}</p></div></section>
  <div class="wrap block">
    ${q.waiting.length ? table("Waits for", q.waiting.map((s) => [`${pull(gh, s.pr)}<small>${time(s.openedAt)}</small>`, person(s.account || "ghost"), task(site, s.problem), esc(WAITS[s.waitingFor] || s.waitingFor)]))
      : `<div class="empty"><p><b>Nobody is waiting.</b></p></div>`}
    ${q.count > q.waiting.length ? `<p class="aside after">And ${count(q.count - q.waiting.length, "more", "more")}.</p>` : ""}
    <p class="aside after"><a href="${gh("pulls")}">All open pull requests on GitHub</a></p></div>
  <div class="wrap block"><h2>Why some wait</h2>
    <p class="lede">Each account gets ${q.mostPerAccountPerDay} submissions a day recorded, and of those that lower the record by less than 1%, or have a bound with more than 100 digits, ${q.perAccountPerDay} a day. All accounts together get ${q.othersPerDay} a day that do not beat the record. The rest follow on the next days. A pull request whose check has not finished waits here too, for up to ${count(q.waitDays, "day")}.</p></div>` };
}
