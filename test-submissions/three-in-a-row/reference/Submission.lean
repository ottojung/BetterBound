import BetterBound.Problems.ThreeInARow

/-! The reference program with its own bound: accepted, but it earns nothing,
because 65 does not beat the record of 65. -/

open BetterBound BetterBound.Problems.ThreeInARow

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 65 1 := reference_certified

end BetterBoundSubmission
