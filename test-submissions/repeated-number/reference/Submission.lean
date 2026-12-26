import BetterBound.Problems.RepeatedNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.RepeatedNumber

namespace BetterBoundSubmission

theorem certificate : Certified RepeatedNumber.problem reference 1517563 1 :=
  reference_certified

end BetterBoundSubmission
