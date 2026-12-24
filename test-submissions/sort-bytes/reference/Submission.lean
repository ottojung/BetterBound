import BetterBound.Problems.SortBytes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 579 does not beat the record of 579. -/

open BetterBound BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 579 1 := reference_certified

end BetterBoundSubmission
