import BetterBound.Problems.TakeAway

/-! The reference program with its own bound: accepted, but it earns nothing,
because 14009 does not beat the record of 14009. -/

open BetterBound BetterBound.Problems BetterBound.Problems.TakeAway

namespace BetterBoundSubmission

theorem certificate : Certified TakeAway.problem reference 14009 1 :=
  reference_certified

end BetterBoundSubmission
