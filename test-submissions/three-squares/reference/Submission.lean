import BetterBound.Problems.ThreeSquares

/-! The reference program with its own bound: accepted, but it earns nothing,
because 88000158000080 does not beat the record of 88000158000080. -/

open BetterBound BetterBound.Problems.ThreeSquares

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 88000158000080 1 := reference_certified

end BetterBoundSubmission
