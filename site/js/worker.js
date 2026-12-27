// Runs a visitor's program away from the page, so the page stays responsive and
// can end the run at any moment. `proved` is the address of a program that is proved right, or null.
import { attempt } from "./attempt.js";
import { alone } from "./scheme.js";
import { inputs } from "./inputs.js";

addEventListener("message", async ({ data: { proved, ...data } }) => {
  let result;
  try {
    const r = proved && await fetch(proved);
    if (r && !r.ok) throw new Error(r.status);
    result = { proved: r && alone(await r.text()), entry: await inputs(data.facts.id) };
  } catch { postMessage({ result: { problem: "The proved program to compare with did not load. Run it again." } }); return; }
  try {
    result = attempt({ ...data, ...result }, (progress) => postMessage({ progress }));
  } catch { result = { problem: "This run is too much for the browser, so it was stopped." }; }
  postMessage({ result });
});
