// Lists that can be long. The page gets the first rows, and the others are made when somebody
// asks for them or looks for a name, so a list of thousands costs no more than a short one.
import { esc } from "./text.js";

const FOUND = 50; // rows shown for a name that somebody looks for
const lists = new Map(); // what the lists on the page can still show, by number
let last = 0;

// The first rows of a list, and the button for the rest. `row` makes one row from an item and its
// place, and `name` gives the text that a search goes by.
export function long(items, row, first, step, name = null) {
  const id = String(++last), left = items.length - first;
  lists.set(id, { items, row, first, step, name, shown: first });
  return { html: items.slice(0, first).map(row).join(""),
    more: left > 0 ? `<button type="button" class="btn quiet" data-more="${id}">${label(items.length, left, step)}</button>` : "",
    find: (text) => `<label class="find"><span class="sr">${esc(text)}</span><input type="search" placeholder="${esc(text)}" data-find="${id}" autocomplete="off" spellcheck="false"></label>` };
}

const label = (all, left, step) => (left <= step && step >= 100 ? `Show all ${all.toLocaleString("en-US")}` : `Show ${Math.min(left, step)} more`);

// Drop the lists of pages that are gone.
export function forget(page) {
  for (const id of lists.keys()) if (!page.querySelector(`[data-more="${id}"], [data-find="${id}"]`)) lists.delete(id);
}

const body = (el) => el.closest(".listing").querySelector("tbody, ol");

export function more(button) {
  const l = lists.get(button.dataset.more), from = l.shown;
  l.shown = Math.min(l.items.length, from + l.step);
  body(button).insertAdjacentHTML("beforeend", l.items.slice(from, l.shown).map((x, i) => l.row(x, from + i)).join(""));
  const left = l.items.length - l.shown;
  if (left) button.textContent = label(l.items.length, left, l.step); else button.remove();
}

export function find(input) {
  const l = lists.get(input.dataset.find), q = input.value.trim().replace(/^@/, "").toLowerCase(), found = [];
  const all = q ? l.items : l.items.slice(0, l.shown);
  for (let i = 0; i < all.length && (!q || found.length < FOUND); i++) if (!q || l.name(all[i]).includes(q)) found.push(l.row(all[i], i));
  const box = input.closest(".listing"), button = box.querySelector("[data-more]");
  body(input).innerHTML = found.join("");
  box.querySelector(".none").hidden = found.length > 0;
  if (button) button.hidden = Boolean(q);
}
