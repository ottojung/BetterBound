// The addresses of the site's own pages and files.

// The folder that the site is in. The build fills it in from config/site.json.
const ROOT = "{{root}}";

export const file = (path) => `${ROOT}${path}`;

// The address of a page, such as "problems". `choice` is what a visitor chose there, and an empty
// choice is left out.
export function to(page, choice = {}) {
  const query = new URLSearchParams(Object.entries(choice).filter(([, v]) => v));
  return file(`${page && `${page}/`}${query.size ? `?${query}` : ""}`);
}
export const toProblem = (id, choice) => to(`problem/${encodeURIComponent(id)}`, choice);
// A submission is shown on its problem's page. With a file for each of them, tens of thousands would
// not fit into what GitHub Pages takes.
export const toSubmission = (id, submission) => toProblem(id, { submission });

// The names in a page's address: ["problem", "prime"] for the page of the problem "prime".
export const names = (path) => path.slice(ROOT.length).split("/").filter((name) => name && name !== "index.html");
