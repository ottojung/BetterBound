import BetterBound.Problems.ThreeSquares

/-! The reference program with its own bound: accepted, but it earns nothing,
because 895880 does not beat the record of 895880. -/

open BetterBound BetterBound.Problems.ThreeSquares

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 895880 1 := reference_certified

end BetterBoundSubmission
