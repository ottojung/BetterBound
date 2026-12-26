import BetterBound.Problems.SortBits

/-! The reference program with its own bound: accepted, but it earns nothing,
because 10006009 does not beat the record of 10006009. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBits

namespace BetterBoundSubmission

theorem certificate : Certified SortBits.problem reference 10006009 1 :=
  reference_certified

end BetterBoundSubmission
