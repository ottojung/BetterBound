// How the record fell: one step per submission after the first, in order. On a crowded board a step
// stands for several of them, one after another.
import { rat, spot, plain, percent, pointWord, short, niceStep, axisLabel } from "./num.js";
import { esc, day, withAgent } from "./text.js";
import { first, won } from "./board.js";
import { toSubmission } from "./address.js";

const MOST = 240; // steps in one drawing

const level = (s) => { const r = short(s); return (r.exact ? "" : "≈ ") + r.text; };
const value = (s) => { const { n, d } = rat(s); return Number((n * 1000000n) / d) / 1e6; };

export function steps(problem, ledger) {
  const start = first(ledger), subs = ledger.submissions.filter((s) => s !== start);
  if (!subs.length) return "";
  const top = value(ledger.initialRecord), low = value(ledger.record);
  const spread = top - low || top || 1;
  let lo = low - spread * 0.1, hi = top + spread * 0.12;
  if (lo < 0 || low < top * 0.45) lo = 0;
  const step = niceStep(hi - lo, 4);
  lo = Math.floor(lo / step + 1e-9) * step;
  if (!isFinite(hi) || hi <= lo) return "";
  const y = (v) => spot(100 * (1 - (Math.min(v, hi) - lo) / (hi - lo)));

  let grid = "", labels = "";
  for (let i = 0; lo + i * step <= hi + 1e-9; i++) {
    const v = lo + i * step;
    grid += `<line class="grid" x1="0" x2="100%" y1="${y(v)}%" y2="${y(v)}%"/>`;
    labels += `<span style="top:${y(v)}%">${axisLabel(v)}</span>`;
  }

  const each = Math.ceil(subs.length / MOST), groups = [];
  for (let i = 0; i < subs.length; i += each) groups.push(subs.slice(i, i + each));
  const wide = 100 / (groups.length + 1), band = spot(wide);
  let line = `<line class="run" x1="0" x2="${band}%" y1="${y(top)}%" y2="${y(top)}%"/>`;
  const few = subs.length <= 5;
  let runs = few ? `<text class="lvl" x="${band / 2}%" y="${y(top)}%" dy="-9">${level(ledger.initialRecord)}</text>` : "";
  let hits = "", under = `<span>Start<small>the first program</small></span>`;
  const latest = groups.findLastIndex((g) => g.some(won));
  groups.forEach((g, i) => {
    const s = g.findLast(won) || g.at(-1), x0 = spot(wide * (i + 1)), x1 = spot(wide * (i + 2));
    const from = g[0].recordBefore, to = g.at(-1).recordAfter, before = y(value(from)), after = y(value(to));
    const fell = won(s), now = latest >= 0 && i >= latest;
    if (fell) line += `<line class="drop" x1="${x0}%" x2="${x0}%" y1="${before}%" y2="${after}%"/>`;
    line += `<line class="run${now ? " now" : ""}" x1="${x0}%" x2="${x1}%" y1="${after}%" y2="${after}%"/>`;
    if (few && fell) runs += `<text class="lvl${now ? " now" : ""}" x="${x0 + band / 2}%" y="${after}%" dy="-9">${level(to)}</text>`;
    if (!fell) line += `<circle class="miss" cx="${x0 + band / 2}%" cy="${Math.max(y(value(s.bound)), 1.5)}%" r="4"/>`;
    const agent = withAgent(s) ? `<br>${withAgent(s)}` : "";
    const fall = `${plain(from)} → ${plain(to)}, ${percent(from, to)} lower`;
    const tip = g.length > 1 ? `<b>${g.length} submissions</b><br>${fell ? fall : "None below the record"}<br>${day(g[0].recordedAt)} to ${day(g.at(-1).recordedAt)}`
      : fell ? `<b>${esc(s.account)}</b> lowered the record${agent}<br>${fall}<br>${plain(s.points)} ${pointWord(s.points)}, ${day(s.recordedAt)}`
        : `<b>${esc(s.account)}</b> proved ${plain(s.bound)}${agent}<br>Not below the record, so no points<br>${day(s.recordedAt)}`;
    hits += `<a href="${toSubmission(problem.id, s.id)}" aria-label="${esc(s.id)} by ${esc(s.account)}"><rect class="hit" x="${x0}%" width="${band}%" y="0" height="100%" data-tip="${esc(tip)}"/></a>`;
    under += `<span>${esc(s.account)}<small>${day(s.recordedAt)}</small></span>`;
  });
  const axis = few
    ? `<div class="under n${subs.length}">${under}</div>`
    : `<div class="ends"><span>Start</span><span>${subs.length.toLocaleString("en-US")} submissions, oldest to newest</span></div>`;
  return `<figure class="steps${subs.length > 24 ? " dense" : ""}">
    <figcaption>Average steps${lo > 0 ? `, on a scale that starts at ${axisLabel(lo)}` : ""}</figcaption>
    <div class="plot"><div class="ylab" aria-hidden="true">${labels}</div>
      <svg width="100%" height="100%" role="group" aria-label="The record after each submission: from ${plain(ledger.initialRecord)} down to ${plain(ledger.record)} steps">${grid}${line}${runs}${hits}</svg></div>
    ${axis}
  </figure>`;
}
