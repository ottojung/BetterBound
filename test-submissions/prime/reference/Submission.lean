import BetterBound.Problems.Prime

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Prime

namespace BetterBoundSubmission

theorem certificate : Certified Prime.problem reference 12000024000026 1 :=
  reference_certified

end BetterBoundSubmission
