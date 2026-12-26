import BetterBound.Problems.SortBytes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 310155014 does not beat the record of 310155014. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified SortBytes.problem reference 310155014 1 :=
  reference_certified

end BetterBoundSubmission
