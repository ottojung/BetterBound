// All pages of the website, each made from the files that it shows (data.js). The build makes every
// page once and writes it down (scripts/site/pages.mjs). In the browser, main.js makes it again when
// its address has a choice in it, such as a search.
import { plain } from "./num.js";
import { day } from "./text.js";
import { to } from "./address.js";
import { home, problem, submission, missing, KINDS } from "./views.js";
import { how, submit } from "./guide.js";
import { agents, CHOICE } from "./agents.js";
import { queue } from "./queue.js";
import { support } from "./support.js";
import { rules } from "./rules.js";
import { inputs } from "./inputs.js";
import { catalog, entries, newIssue } from "./catalog.js";
import * as data from "./data.js";
import * as long from "./long.js";

// The pages apart from the problems, and what search engines and link previews say of each.
export const PAGES = {
  "": "An open record book for algorithms, for people and AI agents. Every problem has a record: the fewest steps, on average, that a program is proved to take. Lower one and it carries your name.",
  problems: "Problems from sorting a list to Goldbach's conjecture. Each has a record to beat and a page to try a program on.",
  how: "What a step is, how a record is set, and what the machines check before your name goes on it.",
  agents: "One line to paste into an AI agent. It writes a program, proves it and sends it in from your GitHub account.",
  submit: "How to send in a program and its proof, and what happens then.",
  queue: "The submissions that wait to be recorded.",
  rules: "How long a record lasts, and what happens when a problem has a mistake or a record is false.",
  support: "What Better Bound could do with some money behind it.",
};
const about = ({ words, ledger: { record }, closed }) => `${words.plain} ${closed ? "This board is closed." : record === null ? "There is no record yet."
  : `The record is ${plain(record)} steps on average.`}`;

const github = (site) => (path) => `https://github.com/${site.repository}/${path}`;

// The list of problems, once a page needs it.
let list = null;
export async function problems() {
  list ||= entries(await data.get("problems.json"));
  return list;
}
// The choice of problem on some pages, where they are few enough to choose from.
const choice = (site) => (site.front.problems <= CHOICE ? problems() : null);

// The page with these names in its address and this choice: its title and its content, what it is
// about, and which entry of the menu it belongs to.
export async function page(site, [name = "", id, ...rest], query = new URLSearchParams()) {
  const gh = github(site), chosen = query.get("problem"), as = (menu, drawn, says = PAGES[name]) => ({ menu, says, ...drawn }), none = () => as("", missing("page"), "There is no page at this address.");
  long.fresh();
  if (name === "problem" && id && !rest.length) {
    const [one, entry] = await Promise.all([data.board(id), inputs(id).catch(() => null)]), sent = query.get("submission");
    if (!one) return none();
    if (sent) return as("problems", submission(gh, await data.submission(id, sent)));
    if (!one.closed && !entry) throw new Error("a part of the page is missing");
    return as("problems", problem(site, gh, one, entry), about(one));
  }
  if (!Object.hasOwn(PAGES, name) || id) return none();
  if (name === "problems") return as("problems", catalog(site, await problems(), query));
  if (name === "queue") return as("submit", queue(site, gh));
  if (name === "support") return as("", support(site, gh));
  if (name === "rules") return as("how", rules(site, gh));
  if (name === "how") return as("how", how(site, gh));
  if (name === "") return as("", home(site, await Promise.all(KINDS.map(([, x]) => data.board(x)))));
  // The two pages with a choice of problem.
  const [one, all] = await Promise.all([chosen ? data.board(chosen) : null, choice(site)]), open = one && !one.closed ? one : null;
  if (chosen && !one) return as(name, missing("problem"));
  return as(name, name === "agents" ? agents(site, all, open && open.problem) : submit(site, gh, all, open || await data.board(site.front.rows[0].id)));
}

export const full = (title) => (title ? `${title} | Better Bound` : "Better Bound: find a faster algorithm and set the record");

// The links at the bottom of every page.
export function links(site) {
  const gh = github(site);
  return `<p><a href="${gh("")}">Code and proofs on GitHub</a> <a href="${gh("tree/data")}">All records as files</a> <a href="${to("rules")}">Rules</a> <a href="${to("queue")}">Queue</a> <a href="${newIssue(site, "problem")}">Propose a problem</a> <a href="${newIssue(site, "trouble")}">Report trouble</a> <a href="${to("support")}">Support this project</a></p>
    <p class="built">Updated ${day(site.builtAt.slice(0, 10))}</p>`;
}
