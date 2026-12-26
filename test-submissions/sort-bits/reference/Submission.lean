import BetterBound.Problems.SortBits

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBits

namespace BetterBoundSubmission

theorem certificate : Certified SortBits.problem reference 10006009 1 :=
  reference_certified

end BetterBoundSubmission
