import BetterBound.Problems.BestTrade

/-! The reference program with its own bound: accepted, but it earns nothing,
because 10016010 does not beat the record of 10016010. -/

open BetterBound BetterBound.Problems BetterBound.Problems.BestTrade

namespace BetterBoundSubmission

theorem certificate : Certified BestTrade.problem reference 10016010 1 :=
  reference_certified

end BetterBoundSubmission
