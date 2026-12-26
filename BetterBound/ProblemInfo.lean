import BetterBound.Data

/-!
# What the tools know about a problem

Everything here is read off the problem's Lean definition and written to
`BetterBound.Registry` by `scripts/problem-facts.lean`.
-/

namespace BetterBound

/-- What the tools need to know about one problem. -/
structure ProblemInfo where
  /-- The identifier used in submission paths, such as `contains-one`. -/
  id : String
  /-- The full name of the module that defines it. Its `Problem` is `problem` there. -/
  module : String
  /-- The starting record, as numerator and denominator: the bound that
  `reference_certified` proves. -/
  num : Nat
  den : Nat
  /-- The most words a program may have. -/
  maxSize : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- How many inputs the problem has, if a program can be run on all of them
  (`BetterBound.EveryInput`), and otherwise 0. -/
  inputsRun : Nat
  /-- An example of an input, and the reference program's answer. -/
  sample : List Data
  sampleAnswer : Data

/-- The `proof.lean` that proves the bound `num / den` about the program beside it by `proof`,
which is a name or a term from the problem's own namespace. -/
def ProblemInfo.proofFile (p : ProblemInfo) (num den : Nat) (proof : String) : String :=
  let name := (p.module.splitOn ".").getLast?.getD ""
  s!"import {p.module}

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! \"program.scm\"

theorem certificate : Certified {name}.problem program {num} {den} :=
  {name}.{proof}

end Submission
"

/-- How `proof.lean` proves its bound where every input can be run. -/
def runEveryInput : String := "everyInput.certify (by decide +kernel)"

end BetterBound
