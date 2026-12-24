import BetterBound.Problems.SortBytes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 310255014 does not beat the record of 310255014. -/

open BetterBound BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 310255014 1 := reference_certified

end BetterBoundSubmission
