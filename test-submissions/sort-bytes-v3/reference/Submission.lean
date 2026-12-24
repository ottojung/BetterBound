import BetterBound.Problems.SortBytes

/-! The reference program with its own bound: accepted, but it earns nothing,
because 648 does not beat the record of 648. -/

open BetterBound BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 648 1 := reference_certified

end BetterBoundSubmission
