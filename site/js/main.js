// Better Bound's website in the browser. The page is there already, as the build drew it
// (scripts/site/pages.mjs). It is drawn again here if its address has a choice in it.
import { esc } from "./text.js";
import { to, names } from "./address.js";
import { page, problems, full } from "./pages.js";
import { filters, results, address, parse } from "./catalog.js";
import * as meter from "./meter.js";
import * as tryit from "./tryit.js";
import * as data from "./data.js";
import * as long from "./long.js";
import * as topics from "./topics.js";

const app = document.getElementById("app"), tip = document.getElementById("tip"), built = app.innerHTML;
const come = () => { meter.start(app); tryit.start(app); topics.start(app); };
let used = false; // whether the visitor has done anything here yet
for (const what of ["input", "click"]) document.addEventListener(what, () => { used = true; }, { capture: true });

const trouble = (e) => `<section class="band trouble"><div class="wrap"><h1>The records did not load</h1>
    <p class="intro">Reload the page to try again. (${esc(e.message)})</p></div></section>`;

// Whether this is what the build drew. The browser writes some markup in its own way, so it has to
// read this before the two can be compared.
function same(html) {
  const mine = document.createElement("template");
  mine.innerHTML = html;
  return mine.innerHTML === built;
}

async function draw() {
  const chosen = document.documentElement.classList.contains("waiting"); // set at the top of the page
  if (!chosen) come();
  try {
    const { title, html } = await page(await data.site("{{version}}"), names(location.pathname), new URLSearchParams(location.search));
    if (!same(html) && (chosen || !used)) { app.innerHTML = html; come(); } else if (chosen) come();
    document.title = full(title);
  } catch (e) {
    if (chosen) app.innerHTML = trouble(e); // otherwise the page can still be read
    throw e;
  } finally { document.documentElement.classList.remove("waiting"); }
}
const drawn = draw();
drawn.catch(() => {});

// Does what needs the records, once they are there. If they did not load, the page says so.
async function then(act) {
  try { await drawn; await act(); } catch (e) {
    if (!app.querySelector(".trouble")) app.insertAdjacentHTML("afterbegin", trouble(e));
    scrollTo(0, 0);
  }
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
  if (more) then(() => long.more(more));
  const rail = e.target.closest("[data-rail]");
  if (rail) rail.setAttribute("aria-expanded", String(rail.getAttribute("aria-expanded") !== "true"));
});

// The catalog's search and filters: redraw the list, keep the address in step.
async function narrow(el) {
  const list = await problems(), f = { ...parse(location.search, list), [el.name]: el.value.trim() };
  history.replaceState(null, "", address(f));
  document.getElementById("results").innerHTML = results(list, f);
  const form = document.getElementById("filters"), open = form.querySelector("details")?.open;
  form.innerHTML = filters(list, f);
  if (open) form.querySelector("details").open = true;
  if (el.type === "radio") form.querySelector(`[name="${el.name}"]:checked`).focus();
}

document.addEventListener("change", (e) => {
  if (e.target.matches("[data-go]")) location.href = to(e.target.dataset.go, { problem: e.target.value });
});
// After a step back, the box shows the problem that the page is about, and not the one chosen last.
addEventListener("pageshow", () => {
  for (const pick of document.querySelectorAll("[data-go]")) pick.value = pick.querySelector("[selected]")?.value ?? "";
});
document.addEventListener("submit", (e) => e.preventDefault());

document.addEventListener("input", (e) => {
  tryit.typed(e.target);
  if (e.target.matches("[data-filter]")) { then(() => narrow(e.target)); return; }
  if (e.target.matches("[data-find]")) then(() => long.find(e.target));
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
