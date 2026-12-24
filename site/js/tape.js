// The tape: a problem's score drawn as a measuring tape. It started at the
// problem's first record, and every accepted improvement cut a piece off
// the end. A piece's length is the points it earned. While a problem has no
// program at all, the tape is only an outline.
import { cmp, sub, ratio, rat, num, plain, pointWord, niceStep, axisLabel } from "./num.js";
import { esc, day, mark } from "./text.js";

const SMALLEST = 0.7; // percent of the tape; shorter neighbours are drawn as one

function pieces(ledger) {
  const cuts = ledger.submissions.filter((s) => cmp(s.points, "0") > 0).reverse();
  const out = [];
  for (const s of cuts) {
    const from = 100 * ratio(s.recordAfter, ledger.initialRecord);
    const to = 100 * ratio(s.recordBefore, ledger.initialRecord);
    const last = out[out.length - 1];
    if (last && (to - from < SMALLEST || last.to - last.from < SMALLEST)) {
      last.to = to; last.list.push(s);
    } else out.push({ from, to, list: [s] });
  }
  return out;
}

function ticks(total, end, wanted, numbers) {
  const max = Number(rat(total).n) / Number(rat(total).d);
  if (!isFinite(max) || max <= 0) return "";
  const major = niceStep(max, wanted);
  const minor = major / 10 >= 1 || major < 1 ? major / 10 : major >= 5 ? 1 : major / 2 >= 1 ? major / 2 : major;
  let out = "";
  const n = Math.round(major / minor);
  for (let i = 1; i * minor < max * 0.9999; i++) {
    const x = (100 * i * minor) / max, big = i % n === 0, mid = n === 10 && i % 5 === 0;
    const on = x <= end ? "" : " off";
    out += `<line class="tick${on}" x1="${x}%" x2="${x}%" y1="0" y2="${big ? "100%" : mid ? "38%" : "24%"}"/>`;
    if (numbers && big && x <= end && x > 4) {
      out += `<text class="mark${(i / n) % 2 && max / major > 4 ? " odd" : ""}" x="${x}%" dx="-6" y="86%">${axisLabel(i * minor)}</text>`;
    }
  }
  return out;
}

export function tape(problem, ledger, { size = "big", focus = null, link = true, open = false, labels = null, numbers = true, flag = true, ends = true } = {}) {
  const end = 100 * ratio(ledger.record, ledger.initialRecord);
  const cut = pieces(ledger);
  const gap = cut.length ? Math.min(7, 22 / cut.length) : 0;
  const parts = cut.map((p, i) => {
    const s = p.list[0], many = p.list.length > 1;
    const pts = many ? sub(p.list[p.list.length - 1].recordBefore, s.recordAfter) : s.points;
    const tip = labels ? labels[s.id] : many
      ? `<b>${p.list.length} small cuts</b><br>${plain(pts)} ${pointWord(pts)} in all`
      : `<b>${esc(s.account)}</b> cut ${plain(s.points)} ${pointWord(s.points)}<br>${plain(s.recordBefore)} → ${plain(s.recordAfter)}, ${day(s.recordedAt)}`;
    const cls = `piece${focus && p.list.some((x) => x.id === focus) ? " focus" : focus ? " dim" : ""}`;
    const body = `<rect class="${cls}" style="--gap:${(gap * (i + 1)).toFixed(2)}px" x="${p.from}%" width="${Math.max(p.to - p.from, 0.15)}%" y="0" height="100%" data-tip="${esc(tip)}"/>`;
    return link && !many
      ? `<a href="#/submission/${esc(problem.id)}/${esc(s.id)}" aria-label="${esc(s.account)} cut ${plain(s.points)} ${pointWord(s.points)}: ${esc(s.id)}">${body}</a>`
      : body;
  }).join("");
  // Above the longer pieces: whose cut it was, and how much.
  // Left out where the record's own label stands.
  const names = size === "big" ? cut.map((p, i) => {
    const w = p.to - p.from, s = p.list[0];
    if (p.list.length > 1 || w < 4 || (!labels && flag && end < 22 && p.from + w / 2 < end + 18)) return "";
    if (labels) return `<span class="cutter idea" style="left:${p.from}%;width:${w}%;--gap:${(gap * (i + 1)).toFixed(2)}px" aria-hidden="true"><b>${labels[s.id]}</b><i>${i + 1}</i></span>`;
    return `<span class="cutter${w < 11 ? " slim" : w > 40 ? " roomy" : ""}" style="left:${p.from}%;width:${w}%;--gap:${(gap * (i + 1)).toFixed(2)}px" aria-hidden="true">${mark(s.account)}<b>+${num(s.points)}</b></span>`;
  }).join("") : "";
  const label = !numbers ? "A record falls as a cleverer program, a sharper proof and a new theorem each cut a piece off it." : open ? `The tape for ${problem.title}: no program yet, ${plain(ledger.record)} steps to get below.`
    : `The tape for ${problem.title}: it started at ${plain(ledger.initialRecord)} steps and is now ${plain(ledger.record)}.`;
  const above = flag ? `<span class="now">${open ? "Get below" : "Record"}${numbers ? ` <b>${num(ledger.record)}</b>` : ""}</span>` : "";
  const side = end < 22 ? " left" : end < 60 ? " mid" : "";
  return `<figure class="tape ${size}${open ? " open" : ""}" style="--pad:${(gap * cut.length).toFixed(2)}px" aria-label="${esc(label)}">
    ${above || names ? `<div class="flag${flag ? side : ""}" style="--end:${end}%">${above}${names}</div>` : ""}
    <div class="strip"><i class="hook"></i>
      <svg width="100%" height="100%" role="group" aria-label="${esc(label)}">
        <defs><pattern id="hatch" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><line x1="0" y1="0" x2="0" y2="7"/></pattern></defs>
        <rect class="live" x="0" width="${end}%" y="0" height="100%"/>
        ${ticks(ledger.initialRecord, end, size === "big" ? 6 : 4, numbers)}
        ${parts}
        <line class="cut" x1="${end}%" x2="${end}%" y1="-10" y2="112%"/>
      </svg>
    </div>
    ${numbers && ends ? `<figcaption><span>0</span><span>${open ? (flag ? "No program yet" : "") : `Started at ${plain(ledger.initialRecord)} steps`}</span></figcaption>` : ""}
  </figure>`;
}
