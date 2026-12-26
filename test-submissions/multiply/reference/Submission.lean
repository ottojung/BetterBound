import BetterBound.Problems.Multiply

/-! The reference program with its own bound: accepted, but it earns nothing,
because 424520 does not beat the record of 424520. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Multiply

namespace BetterBoundSubmission

theorem certificate : Certified Multiply.problem reference 424520 1 :=
  reference_certified

end BetterBoundSubmission
