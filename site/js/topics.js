// The front page's topics stay on one line: as many as fit, then "..." for the rest.
function fit(nav) {
  const links = [...nav.querySelectorAll("a:not(.rest)")], rest = nav.querySelector(".rest");
  for (const a of links) a.hidden = false;
  const wraps = () => rest.offsetTop > links[0].offsetTop + links[0].offsetHeight / 2;
  for (let i = links.length - 1; i > 0 && wraps(); i--) links[i].hidden = true;
}

export function start(app) {
  const nav = app.querySelector(".topics");
  if (!nav) return;
  fit(nav);
  new ResizeObserver(() => fit(nav)).observe(nav);
  document.fonts.ready.then(() => fit(nav));
}
