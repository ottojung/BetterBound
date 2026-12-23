import BetterBound.Problems.ContainsOne

/-! The reference program with its own bound: accepted, but it earns nothing,
because 11 does not beat the record of 11. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 11 1 := reference_certified

end BetterBoundSubmission
