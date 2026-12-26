// Colors for the programs that the site shows, and for the Lean files on the pages about
// submitting. The text itself never changes, so copying a painted program gives the plain one.
import { esc } from "./text.js";
import { OPERATIONS } from "./scheme.js";

const kinds = (kind, words) => words.map((w) => [w, kind]);
const SCHEME = new Map([...kinds("form", ["define", "if", "let*", "begin"]), ...kinds("op", Object.keys(OPERATIONS))]);
const LEAN = new Map(kinds("form", ["import", "open", "namespace", "def", "theorem", "by", "end"]));

const span = (kind, text) => (kind ? `<span class="p-${kind}">${esc(text)}</span>` : esc(text));

export function scheme(text) {
  let last = "", before = "";
  return text.replace(/;[^\n]*|[()]|[^\s();]+|\s+/g, (t) => {
    if (/^\s/.test(t)) return t;
    // A name right after "(define (" is one that the program gives.
    const named = last === "(" && before === "define";
    [before, last] = [last, t];
    return span(t[0] === ";" ? "note" : named ? "name" : /^(-?\d+|#[tf])$/.test(t) ? "number" : SCHEME.get(t), t);
  });
}

export const lean = (text) => text.replace(/--[^\n]*|"[^"]*"|[A-Za-z_][\w.]*|\d+|[^"\w-]+|[-"]/g, (t) =>
  span(t.startsWith("--") ? "note" : /^["\d]/.test(t) && t !== '"' ? "number" : LEAN.get(t), t));
