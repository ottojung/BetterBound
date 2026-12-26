import BetterBound.Problems.Josephus

/-! The reference program with its own bound: accepted, but it earns nothing,
because 7998 does not beat the record of 7998. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Josephus

namespace BetterBoundSubmission

theorem certificate : Certified Josephus.problem reference 7998 1 :=
  reference_certified

end BetterBoundSubmission
