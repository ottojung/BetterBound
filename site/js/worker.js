// Runs a visitor's program away from the page, so the page stays responsive and
// can end the run at any moment.
import { attempt } from "./attempt.js";

addEventListener("message", ({ data }) => postMessage({ result: attempt(data, (progress) => postMessage({ progress })) }));
