import BetterBound.Problems.AbundantNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.AbundantNumber

namespace BetterBoundSubmission

theorem certificate : Certified AbundantNumber.problem reference 200002200015 1 :=
  reference_certified

end BetterBoundSubmission
