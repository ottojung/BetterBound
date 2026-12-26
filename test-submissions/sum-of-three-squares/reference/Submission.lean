import BetterBound.Problems.SumOfThreeSquares

/-! The reference program with its own bound: accepted, but it earns nothing,
because 88000000158000000080 does not beat the record of 88000000158000000080. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SumOfThreeSquares

namespace BetterBoundSubmission

theorem certificate : Certified SumOfThreeSquares.problem reference 88000000158000000080 1 :=
  reference_certified

end BetterBoundSubmission
