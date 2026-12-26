import BetterBound.Problems.SquareRoot

/-! The reference program with its own bound: accepted, but it earns nothing,
because 14000012 does not beat the record of 14000012. -/

open BetterBound BetterBound.Problems BetterBound.Problems.SquareRoot

namespace BetterBoundSubmission

theorem certificate : Certified SquareRoot.problem reference 14000012 1 :=
  reference_certified

end BetterBoundSubmission
