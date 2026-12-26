import BetterBound.Problems.LookUp

/-! The reference program with its own bound: accepted, but it earns nothing,
because 87125 does not beat the record of 87125. -/

open BetterBound BetterBound.Problems BetterBound.Problems.LookUp

namespace BetterBoundSubmission

theorem certificate : Certified LookUp.problem reference 87125 1 :=
  reference_certified

end BetterBoundSubmission
