import BetterBound.Problems.BalancedBrackets

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.BalancedBrackets

namespace BetterBoundSubmission

theorem certificate : Certified BalancedBrackets.problem reference 9013 1 :=
  reference_certified

end BetterBoundSubmission
