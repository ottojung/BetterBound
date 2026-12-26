import BetterBound.Problems.FewestCoins

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.FewestCoins

namespace BetterBoundSubmission

theorem certificate : Certified FewestCoins.problem reference 5800 1 :=
  reference_certified

end BetterBoundSubmission
