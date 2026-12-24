import BetterBound.Problems.SortFour

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems.SortFour

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 8855 64 := reference_certified

end BetterBoundSubmission
