import BetterBound.Problems.RepeatedNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1517563 does not beat the record of 1517563. -/

open BetterBound BetterBound.Problems BetterBound.Problems.RepeatedNumber

namespace BetterBoundSubmission

theorem certificate : Certified RepeatedNumber.problem reference 1517563 1 :=
  reference_certified

end BetterBoundSubmission
