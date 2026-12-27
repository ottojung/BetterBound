// The text of proof.lean, for the pages and for scripts/try-program.mjs.
import { lowest } from "./num.js";

// proof.lean. `parts` is what stands between the program and the end of the file.
export const proofFile = (modules, parts) => `${modules.map((m) => `import ${m}`).join("\n")}

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

${parts}

end Submission`;

// The whole file where Lean runs every input: only the average changes. Without one, NUM and DEN
// stand in its place.
export function proofFor(p, average) {
  const { n, d } = average === null ? { n: "NUM", d: "DEN" } : lowest(average), name = p.module.split(".").pop();
  return proofFile([`${p.module}.EveryInput`], `theorem certificate : Certified ${name}.problem program ${n} ${d} :=
  ${name}.everyInput.certify (by decide +kernel)`);
}
