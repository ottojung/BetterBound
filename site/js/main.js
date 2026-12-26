// Better Bound's website. Everything shown comes from data/site.json, which
// the build made from the repository. The browser never calls GitHub.
import { esc, code, day } from "./text.js";
import { home, problem, submission } from "./views.js";
import { how, submit } from "./guide.js";
import { agents } from "./agents.js";
import { queue } from "./queue.js";
import { support } from "./support.js";
import { rules } from "./rules.js";
import { scheme } from "./paint.js";
import * as meter from "./meter.js";
import * as tryit from "./tryit.js";
import { catalog, newIssue, entries, filters, results, address, parse } from "./catalog.js";

const app = document.getElementById("app"), tip = document.getElementById("tip");
let site = null, first = true;
const gh = (path) => `https://github.com/${site.repository}/${path}`;

function page([a, b, c], query) {
  if (a === "problems") return ["problems", catalog(site, query)];
  if (a === "agents") return ["agents", agents(site, gh, b)];
  if (a === "problem" && b) return ["problems", problem(site, gh, b)];
  if (a === "submission" && c) return ["problems", submission(site, gh, b, c)];
  if (a === "submit") return ["submit", submit(site, gh, b)];
  if (a === "queue") return ["submit", queue(site, gh)];
  if (a === "support") return ["support", support(site, gh)];
  if (a === "rules") return ["how", rules(site, gh)];
  if (a === "how") return ["how", how(site, gh)];
  return ["home", home(site)];
}

function route() {
  if (!first && location.hash && !location.hash.startsWith("#/")) return; // an in-page link
  const [path, query] = location.hash.replace(/^#\/?/, "").split("?");
  const parts = path.split("/").map((s) => {
    try { return decodeURIComponent(s); } catch { return s; }
  });
  const [nav, { title, html }] = page(parts, query);
  tip.hidden = true;
  app.innerHTML = html;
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
  if (more) {
    const extra = [...more.parentElement.querySelectorAll("[data-extra]")], n = Number(more.dataset.more) || extra.length;
    for (const row of extra.slice(0, n)) { row.hidden = false; row.removeAttribute("data-extra"); }
    if (extra.length <= n) more.remove();
  }
  const rail = e.target.closest("[data-rail]");
  if (rail) rail.setAttribute("aria-expanded", String(rail.getAttribute("aria-expanded") !== "true"));
});

// The catalog's search and filters: redraw the list, keep the address in step.
function narrow(el) {
  const f = { ...parse(location.hash.split("?")[1]), [el.name]: el.value.trim() }, list = entries(site);
  history.replaceState(null, "", address(f));
  document.getElementById("results").innerHTML = results(list, f);
  const form = document.getElementById("filters");
  form.innerHTML = filters(list, f);
  if (el.type === "radio") form.querySelector(`[name="${el.name}"]:checked`).focus();
}

document.addEventListener("change", (e) => {
  if (e.target.matches("[data-go]")) location.hash = `#/${e.target.dataset.go}${e.target.value ? `/${encodeURIComponent(e.target.value)}` : ""}`;
});
document.addEventListener("submit", (e) => e.preventDefault());

// A program's code is fetched when someone opens it.
document.addEventListener("toggle", async (e) => {
  const box = e.target.matches("details[data-src]") && e.target.open && e.target.querySelector("div:empty");
  if (!box) return;
  try {
    const r = await fetch(e.target.dataset.src);
    if (!r.ok) throw new Error(r.status);
    box.innerHTML = code(await r.text(), scheme);
  } catch { box.textContent = "The code did not load. The download above has the same text."; }
}, true);

document.addEventListener("input", (e) => {
  tryit.typed(e.target);
  if (e.target.matches("[data-filter]")) { narrow(e.target); return; }
  if (!e.target.matches("[data-find]")) return;
  const list = e.target.closest(".listing"), q = e.target.value.trim().replace(/^@/, "").toLowerCase();
  let any = false;
  for (const tr of list.querySelectorAll("tbody tr")) {
    tr.hidden = q ? !tr.dataset.name.includes(q) : tr.hasAttribute("data-extra");
    any = any || !tr.hidden;
  }
  list.querySelector(".none").hidden = any;
  const more = list.querySelector("[data-more]");
  if (more) more.hidden = !!q;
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
  const r = await fetch("data/site.json");
  if (!r.ok) throw new Error(`the server answered ${r.status}`);
  site = await r.json();
  document.getElementById("links").innerHTML = `
    <p><b>Better Bound</b> An open record book for algorithms.</p>
    <p><a href="${gh("")}">Code and proofs on GitHub</a> <a href="${gh("tree/data")}">All records as files</a> <a href="#/rules">Rules</a> <a href="#/queue">Queue</a> <a href="${newIssue(site, "problem")}">Propose a problem</a> <a href="${newIssue(site, "trouble")}">Report trouble</a> <a href="#/support">Support this project</a></p>
    <p class="built">Updated ${day(site.builtAt.slice(0, 10))}, ${esc(site.builtAt.slice(11))}${site.dataCommit ? ` from <a href="${gh(`commit/${esc(site.dataCommit)}`)}"><code>${esc(site.dataCommit.slice(0, 10))}</code></a>` : ""}</p>`;
  addEventListener("hashchange", route);
  route();
} catch (e) {
  app.innerHTML = `<section class="band"><div class="wrap"><h1>The records did not load</h1>
    <p class="intro">Reload the page to try again. (${esc(e.message)})</p></div></section>`;
}
