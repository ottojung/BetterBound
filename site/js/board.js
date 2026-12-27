// One problem's leaderboard. There is none across problems, by design.
import { cmp, num, plain, percent, pointWord } from "./num.js";
import { esc, person, count, time, withAgent } from "./text.js";
import { long } from "./long.js";

// Points are never below 0, and exactly "0" for a submission that did not lower the record.
export const won = (s) => s.points !== "0";

// Whoever holds the record leads, and the others who set one follow, by the lowest record
// that each of them set. Points do not decide the order.
export function standings(ledger) {
  const cuts = new Map();
  for (const s of ledger.submissions) if (won(s)) cuts.set(s.account, { cuts: (cuts.get(s.account)?.cuts || 0) + 1, last: s });
  return ledger.balances.map((b) => ({ ...b, ...cuts.get(b.account) }))
    .sort((a, b) => cmp(a.last.recordAfter, b.last.recordAfter)).map((r, i) => ({ ...r, rank: i + 1 }));
}

export const holder = (ledger) => ledger.submissions.findLast(won);

// The program that a board started with: the first one whose proved average is the starting record.
// A new problem has none, and no record, until somebody sends one.
export const first = (ledger) => ledger.submissions.find((s) => s.bound === ledger.initialRecord);

export const SHOWN = 25, MORE = 100;

export function board(ledger) {
  const rows = standings(ledger);
  if (!rows.length) {
    return `<div class="empty"><p><b>First place is open.</b> ${ledger.record === null ? "The first program sets the record, and the next one can beat it." : `Anything below ${num(ledger.record)} steps takes it.`}</p></div>`;
  }
  const row = (r) => {
    const best = r.last.recordAfter;
    return `<tr class="${r.rank === 1 ? "first" : ""}">
      <td class="rank">${r.rank}</td>
      <td class="who"><div>${person(r.account)}${r.rank === 1 ? `<span class="tag">Holds the record</span>` : ""}</div><small>${count(r.cuts, "record")}, ${r.cuts > 1 ? "the last one " : ""}${percent(r.last.recordBefore, r.last.recordAfter)} lower, ${time(r.last.recordedAt)}</small>${withAgent(r.last) ? `<small>${withAgent(r.last)}</small>` : ""}</td>
      <td class="n pts${plain(best).length > 7 ? " long" : ""}">${num(best)}<small>${num(r.points)} ${pointWord(r.points)}</small></td></tr>`;
  };
  const { html, more, find } = long(rows, row, SHOWN, MORE, (r) => r.account.toLowerCase());
  return `<div class="listing">${rows.length > 12 ? find("Find an account") : ""}<table class="board">
    <thead><tr><th class="rank">Rank</th><th>Account</th><th class="n">Average steps</th></tr></thead>
    <tbody>${html}</tbody></table><p class="none" hidden>No account here matches that.</p>${more}</div>`;
}
