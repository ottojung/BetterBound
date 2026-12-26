import BetterBound.Problems.Josephus

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Josephus

namespace BetterBoundSubmission

theorem certificate : Certified Josephus.problem reference 7998 1 :=
  reference_certified

end BetterBoundSubmission
