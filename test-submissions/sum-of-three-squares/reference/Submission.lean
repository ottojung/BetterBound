import BetterBound.Problems.SumOfThreeSquares

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SumOfThreeSquares

namespace BetterBoundSubmission

theorem certificate : Certified SumOfThreeSquares.problem reference 88000000158000000080 1 :=
  reference_certified

end BetterBoundSubmission
