import BetterBound.Problems.DivisibleByThree

/-! The reference program with its own bound: accepted, but it earns nothing,
because 7033/3 does not beat the record of 7033/3. -/

open BetterBound BetterBound.Problems BetterBound.Problems.DivisibleByThree

namespace BetterBoundSubmission

theorem certificate : Certified DivisibleByThree.problem reference 7033 3 :=
  reference_certified

end BetterBoundSubmission
