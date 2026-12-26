/-!
# What the tools know about a problem

Everything here is read off the problem's Lean definition and written to
`BetterBound.Registry` by `scripts/problem-facts.lean`. This file needs nothing else, so that the
recording tool stays small.
-/

namespace BetterBound

/-- What the tools need to know about one problem. -/
structure ProblemInfo where
  /-- The identifier used in submission paths, such as `contains-one`. -/
  id : String
  /-- The full name of the problem's `Problem` constant. -/
  problemConst : String
  /-- The full name of the module that defines it. -/
  module : String
  /-- The starting record B₀, as numerator and denominator: the score that
  `reference_certified` proves. -/
  b0num : Nat
  b0den : Nat
  /-- The size cap P in bytes. -/
  sizeCap : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- How many inputs the checker runs a program on when it is submitted without a
  proof (`BetterBound.EveryInput`): all of them. 0 means that a submission needs a
  proof, because there are too many inputs to run. -/
  inputsRun : Nat
  /-- An input written in R5RS, and what the reference program prints for it with
  `write`, for the comment at the top of a program's Scheme file. -/
  sampleInput : String
  sampleAnswer : String

end BetterBound
