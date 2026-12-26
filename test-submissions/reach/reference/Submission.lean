import BetterBound.Problems.Reach

/-! The reference program with its own bound: accepted, but it earns nothing,
because 199913 does not beat the record of 199913. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Reach

namespace BetterBoundSubmission

theorem certificate : Certified Reach.problem reference 199913 1 :=
  reference_certified

end BetterBoundSubmission
