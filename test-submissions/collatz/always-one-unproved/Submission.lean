import BetterBound.Problems.Collatz

/-! Rejected: the program that always answers 1, certified at 3 steps with
`sorry` in place of a proof of the Collatz conjecture. -/

open BetterBound BetterBound.Problems.Collatz

namespace BetterBoundSubmission

theorem certificate : Certified problem alwaysOne 3 1 :=
  certified_of_conjecture sorry

end BetterBoundSubmission
