import BetterBound.Problems.EditDistance

/-! The reference program with its own bound: accepted, but it earns nothing,
because 842447298 does not beat the record of 842447298. -/

open BetterBound BetterBound.Problems BetterBound.Problems.EditDistance

namespace BetterBoundSubmission

theorem certificate : Certified EditDistance.problem reference 842447298 1 :=
  reference_certified

end BetterBoundSubmission
