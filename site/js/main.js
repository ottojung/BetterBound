// Better Bound's website. Everything shown comes from data/site.json, which
// the build made from the repository. The browser never calls GitHub.
import { esc } from "./text.js";
import { home, problem, submission } from "./views.js";
import { how, submit } from "./guide.js";

const app = document.getElementById("app"), tip = document.getElementById("tip");
let site = null, first = true;
const gh = (path) => `https://github.com/${site.repository}/${path}`;

function page([a, b, c]) {
  if (a === "problem" && b) return ["problems", problem(site, gh, b)];
  if (a === "submission" && c) return ["problems", submission(site, gh, b, c)];
  if (a === "submit") return ["submit", submit(site, gh, b)];
  if (a === "how" || a === "rules") return ["how", how(site, gh)];
  return ["problems", home(site)];
}

function route() {
  if (!first && location.hash && !location.hash.startsWith("#/")) return; // an in-page link
  const parts = location.hash.replace(/^#\/?/, "").split("/").map((s) => {
    try { return decodeURIComponent(s); } catch { return s; }
  });
  const [nav, { title, html }] = page(parts);
  tip.hidden = true;
  app.innerHTML = html;
  document.title = title ? `${title} | Better Bound` : "Better Bound: better algorithms, proven improvements";
  for (const a of document.querySelectorAll("[data-nav]")) {
    if (a.dataset.nav === nav) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
  }
  if (!first) { window.scrollTo(0, 0); app.focus({ preventScroll: true }); }
  first = false;
}

document.addEventListener("click", async (e) => {
  const copy = e.target.closest("[data-copy]"), more = e.target.closest("[data-more]");
  if (copy) {
    try {
      await navigator.clipboard.writeText(copy.parentElement.querySelector("code").textContent);
      copy.textContent = "Copied";
    } catch { copy.textContent = "Select and copy"; }
    setTimeout(() => { copy.textContent = "Copy"; }, 1600);
  }
  if (more) {
    for (const tr of more.parentElement.querySelectorAll("[data-extra]")) { tr.hidden = false; tr.removeAttribute("data-extra"); }
    more.remove();
  }
});

document.addEventListener("input", (e) => {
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
  document.getElementById("footer").innerHTML = `<div class="wrap">
    <p><b>Better Bound</b> Better algorithms. Proven improvements.</p>
    <p><a href="${gh("")}">Code and proofs on GitHub</a> <a href="${gh("tree/data")}">All records as files</a></p>
    <p class="built">Updated ${esc(site.builtAt)}${site.dataCommit ? ` from <a href="${gh(`commit/${esc(site.dataCommit)}`)}"><code>${esc(site.dataCommit.slice(0, 10))}</code></a>` : ""}. This site only shows what is in the repository.</p></div>`;
  addEventListener("hashchange", route);
  route();
} catch (e) {
  app.innerHTML = `<section class="band"><div class="wrap"><h1>The records did not load</h1>
    <p class="intro">Reload the page to try again. (${esc(e.message)})</p></div></section>`;
}
