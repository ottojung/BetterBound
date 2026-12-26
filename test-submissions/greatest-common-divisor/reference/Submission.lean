import BetterBound.Problems.GreatestCommonDivisor

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.GreatestCommonDivisor

namespace BetterBoundSubmission

theorem certificate : Certified GreatestCommonDivisor.problem reference 1114495 1 :=
  reference_certified

end BetterBoundSubmission
