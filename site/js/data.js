// The site's data. The build writes it from the repository (scripts/site/build.py), one file for
// each thing that a page shows, and a file is fetched when a page needs it. The browser never
// calls GitHub.
import { file } from "./address.js";
const files = new Map();
let version = "";

let load = async (path) => {
  const r = await fetch(file(`data/${path}?v=${version}`));
  if (r.status === 404) return null;
  if (!r.ok) throw new Error(`the server answered ${r.status}`);
  return r.json();
};
// The build draws the pages too (scripts/site/pages.mjs), and has a `reader` of its own.
export const from = (reader) => { load = async (path) => reader(path); };

// A file, or null if there is none. What did not load is asked for again the next time.
export function get(path) {
  if (!files.has(path)) {
    const asked = load(path);
    files.set(path, asked);
    asked.catch(() => files.delete(path));
  }
  return files.get(path);
}

// What every page needs. Its version goes with all later requests, so that a browser never
// mixes the files of two builds.
export async function site(v) {
  version = v;
  return get("site.json");
}

const TOGETHER = 100; // submissions in one file, as in scripts/site/build.py
const name = (id) => encodeURIComponent(id);
export const board = (id) => get(`boards/${name(id)}.json`);

// A board and one of its submissions, with its program and its verdict, or null.
export async function submission(id, sid) {
  const b = await board(id), i = b ? b.ledger.submissions.findIndex((s) => s.id === sid) : -1;
  if (i < 0) return null;
  const part = await get(`submissions/${name(id)}/${Math.floor(i / TOGETHER)}.json`);
  return { ...b, submission: { ...b.ledger.submissions[i], ...part?.[i % TOGETHER] } };
}
