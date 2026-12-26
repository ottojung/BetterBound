// One problem's leaderboard. There is none across problems, by design.
import { cmp, num, plain, percent, pointWord } from "./num.js";
import { esc, person, count, time, withAgent } from "./text.js";

// Whoever holds the record leads. The others who set one follow, by the lowest record each
// of them set, and then those who sent something that never was the record. Points do not
// decide the order.
export function standings(ledger) {
  const rows = ledger.balances.map((b) => {
    const mine = ledger.submissions.filter((s) => s.account === b.account);
    const cuts = mine.filter((s) => cmp(s.points, "0") > 0);
    return { ...b, tries: mine.length, cuts: cuts.length, last: cuts[cuts.length - 1] || mine[mine.length - 1] };
  });
  const set = rows.filter((r) => r.cuts).sort((a, b) => cmp(a.last.recordAfter, b.last.recordAfter));
  set.forEach((r, i) => { r.rank = i + 1; });
  return [...set, ...rows.filter((r) => !r.cuts).map((r) => ({ ...r, rank: null }))];
}

export function holder(ledger) {
  return [...ledger.submissions].reverse().find((s) => cmp(s.points, "0") > 0);
}

export const SHOWN = 25;

export function board(ledger) {
  const rows = standings(ledger);
  if (!rows.length) {
    return `<div class="empty"><p><b>First place is open.</b> Anything below ${num(ledger.record)} steps takes it.</p></div>`;
  }
  const body = rows.map((r, i) => {
    const best = r.cuts ? r.last.recordAfter : r.last.bound;
    return `<tr class="${r.rank === 1 ? "first" : ""}" data-name="${esc(r.account.toLowerCase())}"${i >= SHOWN ? " data-extra hidden" : ""}>
      <td class="rank">${r.rank || "–"}</td>
      <td class="who"><div>${person(r.account)}${r.rank === 1 ? `<span class="tag">Holds the record</span>` : ""}</div><small>${r.cuts ? `${count(r.cuts, "record")}, ${r.cuts > 1 ? "the last one " : ""}${percent(r.last.recordBefore, r.last.recordAfter)} lower,` : "No record yet, last try"} ${time(r.last.recordedAt)}</small>${withAgent(r.last) ? `<small>${withAgent(r.last)}</small>` : ""}</td>
      <td class="n pts${plain(best).length > 7 ? " long" : ""}">${num(best)}<small>${num(r.points)} ${pointWord(r.points)}</small></td></tr>`;
  }).join("");
  const find = rows.length > 12
    ? `<label class="find"><span class="sr">Find an account</span><input type="search" placeholder="Find an account" data-find autocomplete="off" spellcheck="false"></label>` : "";
  const more = rows.length > SHOWN ? `<button type="button" class="btn quiet" data-more>Show all ${rows.length}</button>` : "";
  return `<div class="listing">${find}<table class="board">
    <thead><tr><th class="rank">Rank</th><th>Account</th><th class="n">Average steps</th></tr></thead>
    <tbody>${body}</tbody></table><p class="none" hidden>No account here matches that.</p>${more}</div>`;
}
