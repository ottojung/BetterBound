import BetterBound.Problems.SortBytes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 659 does not beat the record of 659. -/

open BetterBound BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 659 1 := reference_certified

end BetterBoundSubmission
