import BetterBound.Problems.GridProduct

/-! The reference program with its own bound: accepted, but it earns nothing,
because 8416134 does not beat the record of 8416134. -/

open BetterBound BetterBound.Problems BetterBound.Problems.GridProduct

namespace BetterBoundSubmission

theorem certificate : Certified GridProduct.problem reference 8416134 1 :=
  reference_certified

end BetterBoundSubmission
