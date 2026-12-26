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

end BetterBound
