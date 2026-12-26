import BetterBound.Problems.DivisibleByThree

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.DivisibleByThree

namespace BetterBoundSubmission

theorem certificate : Certified DivisibleByThree.problem reference 7033 3 :=
  reference_certified

end BetterBoundSubmission
