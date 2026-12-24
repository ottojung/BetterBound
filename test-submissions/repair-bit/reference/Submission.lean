import BetterBound.Problems.RepairBit

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1273/16 does not beat the record of 1273/16. -/

open BetterBound BetterBound.Problems.RepairBit

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 1273 16 := reference_certified

end BetterBoundSubmission
