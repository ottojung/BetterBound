// The text of proof.lean, for the pages and for scripts/try-program.mjs.
import { lowest } from "./num.js";

// proof.lean, with the numbers of the bound. `parts` is what stands between the program and
// the end of the file.
export const proofFile = (p, parts) => `import ${p.module}

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

${parts}

end Submission`;

// The whole file where Lean runs every input: only the average changes.
export function proofFor(p, average) {
  const { n, d } = lowest(average), name = p.module.split(".").pop();
  return proofFile(p, `theorem certificate : Certified ${name}.problem program ${n} ${d} :=
  ${name}.everyInput.certify (by decide +kernel)`);
}
