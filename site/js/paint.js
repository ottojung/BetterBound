// Colors for the programs that the site shows: Scheme, and the Lean file around
// it on the page about submitting. The text itself never changes, so copying a
// painted program gives the plain one.
import { esc } from "./text.js";

const FORMS = "define set! if begin not let";
const OPERATIONS = "make-vector vector-ref vector-set! vector-length vector->number number->vector vector quotient remainder + - * = <";
const LEAN = "import open namespace def theorem by end";
const kinds = (kind, words) => words.split(" ").map((w) => [w, kind]);
const SCHEME = new Map([...kinds("form", FORMS), ...kinds("op", OPERATIONS)]);
const WORDS = new Map(kinds("form", LEAN));

const span = (kind, text) => (kind ? `<span class="p-${kind}">${esc(text)}</span>` : esc(text));

export function scheme(text) {
  let last = "", before = "";
  return text.replace(/;[^\n]*|"[^"]*"?|[()]|[^\s();"]+|\s+/g, (t) => {
    if (/^\s/.test(t)) return t;
    // A name right after "(define" or "(define (" is one that the program gives.
    const named = (last === "define" || (last === "(" && before === "define")) && t !== "(";
    [before, last] = [last, t];
    return span(t[0] === ";" ? "note" : named ? "name" : /^-?\d+$/.test(t) ? "number" : SCHEME.get(t), t);
  });
}

// A Lean file with a Scheme program between quotes.
export const lean = (text) => text.replace(/--[^\n]*|"([^"]*)"|[A-Za-z_][\w.]*|\d+|[^"\w-]+|[-"]/g, (t, program) =>
  (program !== undefined ? `&quot;${scheme(program)}&quot;` : span(t.startsWith("--") ? "note" : /^\d/.test(t) ? "number" : WORDS.get(t), t)));
