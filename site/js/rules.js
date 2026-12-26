// What happens to a record when Better Bound changes, and the trial before the launch.
// config/site.json says whether the trial is still on.
import { esc } from "./text.js";

// A line for the front page, and one for the pages about submitting.
export const early = (site) => (site.trial
  ? `<p class="story">You are early. Boards can still start over until the public launch. <a href="#/rules">What lasts</a></p>` : "");
export const lasts = (site) => (site.trial
  ? `<p>Boards can still start over until the public launch. From then on, <a href="#/rules">a record stays</a>.</p>`
  : `<p><a href="#/rules">A record stays</a> for as long as it is true.</p>`);

export function rules(site, gh) {
  const owner = site.repository.split("/")[0], section = (title, text) => `<section><h2>${title}</h2><div><p>${text}</p></div></section>`;
  return { title: "The rules", html: `
  <section class="band"><div class="wrap"><h1>A record stays for as long as it is true</h1>
    <p class="intro">It keeps its place, its name and its points, also when Better Bound itself changes.</p>
    ${site.trial ? `<p class="story"><b>This starts with the public launch.</b> Until then we are trying things out with the first visitors, and any board can start over.</p>` : ""}</div></section>
  <div class="wrap block guide">
    ${section("Lean gets a new version", "Records stay. Each one says which version checked it. If a version turns out to have let something false through, the records it checked are checked again.")}
    ${section("A rule gets looser", "The board goes on. A longer program may be allowed one day, or the language may get a new operation. What was proved before is still true.")}
    ${section("A problem has a mistake", "Its board closes and stays on the site, with every record and all the points. The repaired problem opens under a new name, with a board of its own.")}
    ${section("A record is false", "It is taken down, and the reason is public. The points of everybody else are worked out again as if it had never been there.")}
    ${section("Two people disagree", `<a href="https://github.com/${esc(owner)}">@${esc(owner)}</a> decides, in public. <a href="${gh("issues/new?template=trouble.yml")}">Say what is wrong</a>.`)}
  </div>` };
}
