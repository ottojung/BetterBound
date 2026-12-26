import BetterBound.Problems.Multiply

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Multiply

namespace BetterBoundSubmission

theorem certificate : Certified Multiply.problem reference 424520 1 :=
  reference_certified

end BetterBoundSubmission
