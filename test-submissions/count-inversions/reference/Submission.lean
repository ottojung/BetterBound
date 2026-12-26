import BetterBound.Problems.CountInversions

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1098549035 does not beat the record of 1098549035. -/

open BetterBound BetterBound.Problems BetterBound.Problems.CountInversions

namespace BetterBoundSubmission

theorem certificate : Certified CountInversions.problem reference 1098549035 1 :=
  reference_certified

end BetterBoundSubmission
