// Small text and markup helpers shared by the pages.

export function esc(s) {
  return String(s).replace(/[&<>"']/g, (c) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  }[c]));
}

const DAY = new Intl.DateTimeFormat("en-US", { day: "numeric", month: "short", year: "numeric", timeZone: "UTC" });
export const day = (iso) => (isNaN(new Date(iso)) ? esc(iso) : DAY.format(new Date(iso)));
export const time = (iso) => `<time datetime="${esc(iso)}" title="${esc(String(iso).replace("T", " ").replace("Z", " UTC"))}">${day(iso)}</time>`;

export const count = (n, one, many = one + "s") => `${n.toLocaleString("en-US")} ${n === 1 ? one : many}`;

// 2000000000 -> "2 billion"
export function big(n) {
  for (const [size, word] of [[1e12, "trillion"], [1e9, "billion"], [1e6, "million"]]) {
    if (n >= size) return `${Number((n / size).toFixed(1))} ${word}`;
  }
  return n.toLocaleString("en-US");
}

// Text to copy. `paint` (see paint.js) colors it when it is a program.
const breakable = (text) => esc(text).replace(/https:\S+/g, (url) => url.replace(/(?<![:/])\/(?!\/)/g, "/<wbr>"));
export const code = (text, paint = breakable) =>
  `<div class="code"><button type="button" class="copy" data-copy>Copy</button><pre><code>${paint(text)}</code></pre></div>`;

// Each account's own mark: four bars cut to lengths taken from its name.
const TINTS = ["#ffd95a", "#9fd8c4", "#f7b2a0", "#b9c7f2", "#d9c3ee", "#c5dc9a"];
export function mark(account) {
  let h = 2166136261;
  for (const c of account.toLowerCase()) h = Math.imul(h ^ c.codePointAt(0), 16777619) >>> 0;
  const bars = [0, 1, 2, 3].map((i) => {
    const w = 7 + ((h >>> (4 * i + 3)) % 14);
    return `<rect x="5" y="${6 + i * 5.4}" width="${w}" height="3.6" rx=".8"/>`;
  }).join("");
  return `<svg class="mark-id" viewBox="0 0 32 32" aria-hidden="true"><rect width="32" height="32" rx="7" style="fill:${TINTS[h % TINTS.length]}"/>${bars}</svg>`;
}

// The agent and model that a submission's file names, as "with Claude Code, Claude
// Opus 5", or nothing. It is the submitter's own word, so it is plain text, never a link.
export const madeBy = (s) => [s.agent, s.model].filter(Boolean).map(esc).join(", ");
export const withAgent = (s) => (madeBy(s) ? `with ${madeBy(s)}` : "");

export const person = (account) =>
  `<a class="person" href="https://github.com/${encodeURIComponent(account)}">${mark(account)}<span>${esc(account)}</span></a>`;
