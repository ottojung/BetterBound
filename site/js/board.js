// One problem's leaderboard. There is none across problems, by design.
import { cmp, num, plain, percent, pointWord } from "./num.js";
import { esc, person, count, time, withAgent } from "./text.js";

// Whoever holds the record leads, and the others who set one follow, by the lowest record
// that each of them set. Points do not decide the order.
export function standings(ledger) {
  return ledger.balances.map((b) => {
    const cuts = ledger.submissions.filter((s) => s.account === b.account && cmp(s.points, "0") > 0);
    return { ...b, cuts: cuts.length, last: cuts[cuts.length - 1] };
  }).sort((a, b) => cmp(a.last.recordAfter, b.last.recordAfter)).map((r, i) => ({ ...r, rank: i + 1 }));
}

export function holder(ledger) {
  return [...ledger.submissions].reverse().find((s) => cmp(s.points, "0") > 0);
}

// The program that a board started with: the first one whose proved average is the starting record.
// A new problem has none, and no record, until somebody sends one.
export const first = (ledger) => ledger.submissions.find((s) => s.bound === ledger.initialRecord);

export const SHOWN = 25;

export function board(ledger) {
  const rows = standings(ledger);
  if (!rows.length) {
    return `<div class="empty"><p><b>First place is open.</b> ${ledger.record === null ? "The first program sets the record, and the next one can beat it." : `Anything below ${num(ledger.record)} steps takes it.`}</p></div>`;
  }
  const body = rows.map((r, i) => {
    const best = r.last.recordAfter;
    return `<tr class="${r.rank === 1 ? "first" : ""}" data-name="${esc(r.account.toLowerCase())}"${i >= SHOWN ? " data-extra hidden" : ""}>
      <td class="rank">${r.rank}</td>
      <td class="who"><div>${person(r.account)}${r.rank === 1 ? `<span class="tag">Holds the record</span>` : ""}</div><small>${count(r.cuts, "record")}, ${r.cuts > 1 ? "the last one " : ""}${percent(r.last.recordBefore, r.last.recordAfter)} lower, ${time(r.last.recordedAt)}</small>${withAgent(r.last) ? `<small>${withAgent(r.last)}</small>` : ""}</td>
      <td class="n pts${plain(best).length > 7 ? " long" : ""}">${num(best)}<small>${num(r.points)} ${pointWord(r.points)}</small></td></tr>`;
  }).join("");
  const find = rows.length > 12
    ? `<label class="find"><span class="sr">Find an account</span><input type="search" placeholder="Find an account" data-find autocomplete="off" spellcheck="false"></label>` : "";
  const more = rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : "";
  return `<div class="listing">${find}<table class="board">
    <thead><tr><th class="rank">Rank</th><th>Account</th><th class="n">Average steps</th></tr></thead>
    <tbody>${body}</tbody></table><p class="none" hidden>No account here matches that.</p>${more}</div>`;
}
