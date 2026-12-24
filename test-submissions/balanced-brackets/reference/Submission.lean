import BetterBound.Problems.BalancedBrackets

/-! The reference program with its own bound: accepted, but it earns nothing,
because 9013 does not beat the record of 9013. -/

open BetterBound BetterBound.Problems.BalancedBrackets

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 9013 1 := reference_certified

end BetterBoundSubmission
