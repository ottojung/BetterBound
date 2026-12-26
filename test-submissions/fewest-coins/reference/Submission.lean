import BetterBound.Problems.FewestCoins

/-! The reference program with its own bound: accepted, but it earns nothing,
because 5800 does not beat the record of 5800. -/

open BetterBound BetterBound.Problems BetterBound.Problems.FewestCoins

namespace BetterBoundSubmission

theorem certificate : Certified FewestCoins.problem reference 5800 1 :=
  reference_certified

end BetterBoundSubmission
