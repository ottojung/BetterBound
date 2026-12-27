// Better Bound's website. Everything shown comes from files that the build made from the
// repository (data.js). A page is drawn when the files that it shows are there.
import { esc, day } from "./text.js";
import { home, problem, submission, missing, KINDS } from "./views.js";
import { how, submit } from "./guide.js";
import { agents, CHOICE } from "./agents.js";
import { queue } from "./queue.js";
import { support } from "./support.js";
import { rules } from "./rules.js";
import * as meter from "./meter.js";
import { inputs } from "./inputs.js";
import * as tryit from "./tryit.js";
import * as data from "./data.js";
import * as long from "./long.js";
import { catalog, newIssue, entries, filters, results, address, parse } from "./catalog.js";

const app = document.getElementById("app"), tip = document.getElementById("tip");
let site = null, first = true, list = null, turn = 0, slow = 0;
const gh = (path) => `https://github.com/${site.repository}/${path}`;

// The list of problems, once a page needs it.
async function problems() {
  list ||= entries(await data.get("problems.json"));
  return list;
}
// The choice of problem on some pages, where they are few enough to choose from.
const choice = () => (site.front.problems <= CHOICE ? problems() : null);

async function page([a, b, c], query) {
  if (a === "problems") return ["problems", catalog(site, await problems(), query)];
  if (a === "agents") {
    const [one, all] = await Promise.all([b ? data.board(b) : null, choice()]);
    if (b && !one) return ["agents", missing("problem")];
    return ["agents", agents(site, all, one && !one.closed ? one.problem : null)];
  }
  if (a === "problem" && b) {
    const [one, entry] = await Promise.all([data.board(b), inputs(b).catch(() => null)]);
    if (one && !one.closed && !entry) throw new Error("a part of the page is missing");
    return ["problems", problem(site, gh, one, entry)];
  }
  if (a === "submission" && c) return ["problems", submission(gh, await data.submission(b, c))];
  if (a === "submit") {
    const [one, all] = await Promise.all([b ? data.board(b) : null, choice()]);
    if (b && !one) return ["submit", missing("problem")];
    return ["submit", submit(site, gh, all, one && !one.closed ? one : await data.board(site.front.rows[0].id))];
  }
  if (a === "queue") return ["submit", queue(site, gh)];
  if (a === "support") return ["support", support(site, gh)];
  if (a === "rules") return ["how", rules(site, gh)];
  if (a === "how") return ["how", how(site, gh)];
  if (a) return ["", missing("page")];
  return ["home", home(site, await Promise.all(KINDS.map(([, id]) => data.board(id))))];
}

const trouble = (e) => `<section class="band"><div class="wrap"><h1>The records did not load</h1>
    <p class="intro">Reload the page to try again. (${esc(e.message)})</p></div></section>`;

async function route() {
  if (!first && location.hash && !location.hash.startsWith("#/")) return; // an in-page link
  // An in-page link that somebody opens on its own shows the front page.
  const [path, query] = (location.hash.startsWith("#/") ? location.hash.slice(2) : "").split("?");
  const parts = path.split("/").map((s) => {
    try { return decodeURIComponent(s); } catch { return s; }
  });
  const mine = ++turn;
  clearTimeout(slow);
  slow = setTimeout(() => document.body.classList.add("loading"), 300);
  let drawn;
  try { drawn = await page(parts, query); } catch (e) { drawn = ["", { title: "", html: trouble(e) }]; }
  if (mine !== turn) return; // somebody went on to another page before this one was there
  const [nav, { title, html }] = drawn;
  tip.hidden = true;
  app.innerHTML = html;
  long.forget(app);
  clearTimeout(slow);
  document.body.classList.remove("loading");
  document.title = title ? `${title} | Better Bound` : "Better Bound: find a faster algorithm and set the record";
  for (const a of document.querySelectorAll("[data-nav]")) {
    if (a.dataset.nav === nav) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
  }
  if (!first) { window.scrollTo(0, 0); app.focus({ preventScroll: true }); }
  if (parts[0] === "how" && parts[1]) document.getElementById(parts[1])?.scrollIntoView();
  first = false;
  meter.start(app);
  tryit.start(app);
}

document.addEventListener("click", async (e) => {
  tryit.click(e.target);
  const copy = e.target.closest("[data-copy]"), more = e.target.closest("[data-more]");
  if (copy) {
    try {
      await navigator.clipboard.writeText(copy.parentElement.querySelector("code").textContent);
      copy.textContent = "Copied";
    } catch { copy.textContent = "Select and copy"; }
    setTimeout(() => { copy.textContent = "Copy"; }, 1600);
  }
  if (more) long.more(more);
  const rail = e.target.closest("[data-rail]");
  if (rail) rail.setAttribute("aria-expanded", String(rail.getAttribute("aria-expanded") !== "true"));
});

// The catalog's search and filters: redraw the list, keep the address in step.
function narrow(el) {
  const f = { ...parse(location.hash.split("?")[1], list), [el.name]: el.value.trim() };
  history.replaceState(null, "", address(f));
  document.getElementById("results").innerHTML = results(list, f);
  const form = document.getElementById("filters"), open = form.querySelector("details")?.open;
  form.innerHTML = filters(list, f);
  if (open) form.querySelector("details").open = true;
  if (el.type === "radio") form.querySelector(`[name="${el.name}"]:checked`).focus();
}

document.addEventListener("change", (e) => {
  if (e.target.matches("[data-go]")) location.hash = `#/${e.target.dataset.go}${e.target.value ? `/${encodeURIComponent(e.target.value)}` : ""}`;
});
document.addEventListener("submit", (e) => e.preventDefault());

document.addEventListener("input", (e) => {
  tryit.typed(e.target);
  if (e.target.matches("[data-filter]")) { narrow(e.target); return; }
  if (e.target.matches("[data-find]")) long.find(e.target);
});

function showTip(target, x, y) {
  tip.innerHTML = target.dataset.tip;
  tip.hidden = false;
  const w = tip.offsetWidth, h = tip.offsetHeight;
  tip.style.left = `${Math.max(8, Math.min(x - w / 2, innerWidth - w - 8))}px`;
  tip.style.top = `${y - h - 14 < 8 ? y + 18 : y - h - 14}px`;
}
document.addEventListener("pointermove", (e) => {
  const t = e.target.closest && e.target.closest("[data-tip]");
  if (t) showTip(t, e.clientX, e.clientY); else tip.hidden = true;
});
document.addEventListener("focusin", (e) => {
  const t = e.target.querySelector && e.target.matches("svg a") && e.target.querySelector("[data-tip]");
  if (t) { const r = t.getBoundingClientRect(); showTip(t, r.x + r.width / 2, r.y); }
});
document.addEventListener("focusout", () => { tip.hidden = true; });
document.addEventListener("scroll", () => { tip.hidden = true; }, { passive: true });

try {
  site = await data.site("{{version}}");
  document.getElementById("links").innerHTML = `
    <p><a href="${gh("")}">Code and proofs on GitHub</a> <a href="${gh("tree/data")}">All records as files</a> <a href="#/rules">Rules</a> <a href="#/queue">Queue</a> <a href="${newIssue(site, "problem")}">Propose a problem</a> <a href="${newIssue(site, "trouble")}">Report trouble</a> <a href="#/support">Support this project</a></p>
    <p class="built">Updated ${day(site.builtAt.slice(0, 10))}</p>`;
  addEventListener("hashchange", route);
  await route();
} catch (e) { app.innerHTML = trouble(e); }
