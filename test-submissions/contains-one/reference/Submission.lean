import BetterBound.Problems.ContainsOne

/-! The reference program with its own bound: accepted, but it earns nothing,
because 13 does not beat the record of 13. -/

open BetterBound BetterBound.Problems BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified ContainsOne.problem reference 13 1 :=
  reference_certified

end BetterBoundSubmission
