import BetterBound.Problems.GreatestCommonDivisor

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1114495 does not beat the record of 1114495. -/

open BetterBound BetterBound.Problems.GreatestCommonDivisor

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 1114495 1 := reference_certified

end BetterBoundSubmission
