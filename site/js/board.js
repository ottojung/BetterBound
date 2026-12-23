// One problem's leaderboard. There is none across problems, by design.
import { cmp, ratio, num, plain } from "./num.js";
import { esc, person, count, time } from "./text.js";

export function standings(ledger) {
  const rows = ledger.balances.map((b) => {
    const mine = ledger.submissions.filter((s) => s.account === b.account);
    const cuts = mine.filter((s) => cmp(s.points, "0") > 0);
    return { ...b, tries: mine.length, cuts: cuts.length, last: cuts[cuts.length - 1] || mine[mine.length - 1] };
  }).sort((a, b) => cmp(b.points, a.points) || a.account.localeCompare(b.account));
  rows.forEach((r, i) => { r.rank = i && cmp(r.points, rows[i - 1].points) === 0 ? rows[i - 1].rank : i + 1; });
  return rows;
}

export function holder(ledger) {
  return [...ledger.submissions].reverse().find((s) => cmp(s.points, "0") > 0);
}

export const SHOWN = 25;

export function board(ledger) {
  const rows = standings(ledger), king = holder(ledger);
  if (!rows.length) {
    return `<div class="empty"><p><b>This board is empty.</b> The first proof below ${num(ledger.record)} steps takes first place.</p></div>`;
  }
  const body = rows.map((r, i) => {
    const share = 100 * ratio(r.points, ledger.issued);
    const tag = king && king.account === r.account ? `<span class="tag">Holds the record</span>` : "";
    return `<tr class="${r.rank === 1 && cmp(r.points, "0") > 0 ? "first" : ""}" data-name="${esc(r.account.toLowerCase())}"${i >= SHOWN ? " data-extra hidden" : ""}>
      <td class="rank">${cmp(r.points, "0") > 0 ? r.rank : "–"}</td>
      <td class="who"><div>${person(r.account)}${tag}</div><small>${r.cuts ? `${count(r.cuts, "cut")}, last` : "No points yet, last try"} ${r.last ? time(r.last.recordedAt) : ""}</small></td>
      <td class="share wide"><span class="bar" title="${share.toFixed(1)}% of the points won so far">${share ? `<i style="width:${share}%"></i>` : ""}</span></td>
      <td class="n pts">${num(r.points)}</td></tr>`;
  }).join("");
  const find = rows.length > 12
    ? `<label class="find"><span class="sr">Find an account</span><input type="search" placeholder="Find an account" data-find autocomplete="off" spellcheck="false"></label>` : "";
  const more = rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : "";
  const lone = rows.length === 1
    ? `<p class="aside">One account so far. Any proof below ${num(ledger.record)} puts another name here.</p>` : "";
  return `<div class="listing">${find}<table class="board">
    <thead><tr><th class="rank">Rank</th><th>Account</th><th class="wide">Share of points won</th><th class="n">Points</th></tr></thead>
    <tbody>${body}</tbody></table><p class="none" hidden>No account here matches that.</p>${more}${lone}</div>`;
}

export function podium(ledger) {
  const rows = standings(ledger).filter((r) => cmp(r.points, "0") > 0).slice(0, 3);
  if (!rows.length) return `<p class="aside">Nobody has points here yet. The first proof below ${plain(ledger.record)} takes first place.</p>`;
  return `<ol class="podium">${rows.map((r) => `<li><span class="rank">${r.rank}</span>${person(r.account)}<b>${num(r.points)}</b></li>`).join("")}</ol>`;
}
