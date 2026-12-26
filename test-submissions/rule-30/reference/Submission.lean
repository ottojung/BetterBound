import BetterBound.Problems.Rule30

/-! The reference program with its own bound: accepted, but it earns nothing,
because 520005800030 does not beat the record of 520005800030. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Rule30

namespace BetterBoundSubmission

theorem certificate : Certified Rule30.problem reference 520005800030 1 :=
  reference_certified

end BetterBoundSubmission
