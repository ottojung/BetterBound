// The queue: submissions that wait for a check, as they stood when the site was
// built, and the limits that keep the checks from jamming. The site is static, so
// the page says when it was true and links to the list on GitHub.
import { esc, person, count } from "./text.js";

const STATES = {
  checking: "Being checked",
  waiting: "Waiting for its turn",
  limited: "Waiting for its account's limit",
  held: "Held for a person to look at",
};
const clock = (iso) => `<time datetime="${esc(iso)}">${new Date(iso).toLocaleString("en-US", { month: "short", day: "numeric", hour: "numeric", minute: "2-digit" })}</time>`;

function row(site, gh, s) {
  const p = site.problems.find((x) => x.id === s.problem);
  return `<tr><td><a href="${gh(`pull/${encodeURIComponent(s.pr)}`)}">#${esc(s.pr)}</a><small>${clock(s.since)}</small></td>
    <td>${person(s.account)}</td>
    <td class="wide">${p ? `<a href="#/problem/${esc(p.id)}">${esc(p.title)}</a>` : esc(s.problem)}</td>
    <td>${esc(STATES[s.state] || s.state)}${s.reason ? `<small>${esc(s.reason)}</small>` : ""}</td></tr>`;
}

// One sentence on the queue, for the page about submitting.
export function line(site) {
  const q = site.queue;
  if (!q) return "";
  if (q.paused) return `<p><b>Checks are paused.</b> ${esc(q.paused)}</p>`;
  return `<p>${q.open.length ? `${count(q.open.length, "submission")} in the queue at ${clock(q.asOf)}.` : `The queue was empty at ${clock(q.asOf)}.`} <a href="#/queue">See the queue and the limits</a></p>`;
}

export function queue(site, gh) {
  const q = site.queue, live = gh("pulls?q=is%3Aopen+is%3Apr");
  const limits = q ? [[q.perHour, "an hour"], [q.perDay, "a day"]].filter(([n]) => n) : [];
  return { title: "Queue", html: `
  <section class="band slim"><div class="wrap"><h1>${q && q.paused ? "Checks are paused" : "The queue"}</h1>
    <p class="intro">${q && q.paused ? `${esc(q.paused)} You can still open a pull request, and it is checked once checks start again.`
      : "GitHub's machines check submissions one after another, a few at a time. This page shows what waits."}</p></div></section>
  <div class="wrap block">
    <p class="lede">${q ? `As it stood at ${clock(q.asOf)}.` : "This build of the site has no queue data."} <a href="${live}">See it live on GitHub</a></p>
    ${q ? (q.open.length ? `<div class="listing"><table class="log"><thead><tr><th>Pull request</th><th>Account</th><th class="wide">Problem</th><th>State</th></tr></thead>
      <tbody>${q.open.map((s) => row(site, gh, s)).join("")}</tbody></table></div>`
      : `<div class="empty"><p><b>Nothing is waiting.</b> A submission sent now is next.</p></div>`) : ""}</div>
  ${limits.length ? `<div class="wrap block"><h2>The limits</h2><div class="cols">
    <div><h3>Per person</h3><p>One GitHub account gets up to ${limits.map(([n, per]) => `${count(n, "check")} ${per}`).join(" and ")}. A submission over the limit stays open and waits. Nothing is lost.</p></div>
    <div><h3>Why there are limits</h3><p>Every check takes several minutes on machines that everyone shares. The limits keep one person, or one busy agent, from filling the queue.</p></div>
    <div><h3>Save your turns</h3><p>Run <code>scripts/check-submission.sh</code> at home first. It gives the same verdict and has no limit.</p></div></div></div>` : ""}
  <div class="wrap block"><h2>When a submission is held</h2>
    <p class="lede">A result that would be news far beyond this site, such as a proof of the Collatz conjecture, waits until a person has looked at it. The bot says so on the pull request. Being held is not a rejection.</p></div>` };
}
