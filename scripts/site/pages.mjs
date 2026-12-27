// Writes the pages of a built site: node scripts/site/pages.mjs OUT_DIR
//
// build.py runs this last. Each page becomes a file of its own, so that search engines, link previews
// and readers without JavaScript get what it says. The browser's own code draws it, from the files
// that the build has just written. Also writes the page for an address that does not exist, and the
// list of all pages for search engines.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const out = pathToFileURL(`${resolve(process.argv[2])}/`), read = (path) => readFileSync(new URL(path, out), "utf8");
const site = JSON.parse(read("data/site.json")), root = new URL(site.url).pathname;
const code = (name) => import(new URL(`js/${name}.js?v=${site.version}`, out));
const [{ PAGES, page, full, links }, { esc }, { to, toProblem, names }, data] = await Promise.all(["pages", "text", "address", "data"].map(code));
data.from((path) => {
  try { return JSON.parse(read(`data/${path}`)); } catch (e) { if (e.code === "ENOENT") return null; throw e; }
});

const template = readFileSync(new URL("page.html", import.meta.url), "utf8"), bottom = links(site);
async function write(path, file, address) {
  const { title, says, menu, html } = await page(site, names(path));
  const values = { title: esc(full(title)), heading: esc(title || "Find a faster algorithm and set the record"), says: esc(says), address: esc(address),
    [`in ${menu}`]: ' aria-current="page"', content: html, links: bottom, root, url: site.url, version: site.version };
  const target = new URL(file, out);
  mkdirSync(new URL(".", target), { recursive: true });
  writeFileSync(target, template.replace(/\{\{([\w ]+)\}\}/g, (_, name) => values[name] ?? ""));
}

const all = [...JSON.parse(read("data/problems.json")), ...site.closed].map((p) => toProblem(p.id));
const paths = [...Object.keys(PAGES).map((name) => to(name)), ...all], address = (path) => new URL(path, site.url).href;
for (const path of paths) await write(path, `${path.slice(root.length)}index.html`, address(path));
await write(to("404"), "404.html", site.url); // GitHub Pages answers with this file where there is no page
writeFileSync(new URL("sitemap.xml", out), `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${paths.map((path) => `<url><loc>${esc(address(path))}</loc></url>`).join("\n")}
</urlset>
`);
writeFileSync(new URL("robots.txt", out), `User-agent: *\nAllow: /\nSitemap: ${site.url}sitemap.xml\n`);
