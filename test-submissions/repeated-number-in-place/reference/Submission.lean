import BetterBound.Problems.RepeatedNumberInPlace

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1517563 does not beat the record of 1517563. -/

open BetterBound BetterBound.Problems BetterBound.Problems.RepeatedNumberInPlace

namespace BetterBoundSubmission

theorem certificate : Certified RepeatedNumberInPlace.problem RepeatedNumber.reference 1517563 1 :=
  reference_certified

end BetterBoundSubmission
