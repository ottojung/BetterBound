import BetterBound.Problems.AbundantNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because 200002200015 does not beat the record of 200002200015. -/

open BetterBound BetterBound.Problems BetterBound.Problems.AbundantNumber

namespace BetterBoundSubmission

theorem certificate : Certified AbundantNumber.problem reference 200002200015 1 :=
  reference_certified

end BetterBoundSubmission
