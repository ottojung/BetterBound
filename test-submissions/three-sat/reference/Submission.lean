import BetterBound.Problems.ThreeSat

/-! The reference program with its own bound: accepted, but it earns nothing,
because 22073383 does not beat the record of 22073383. -/

open BetterBound BetterBound.Problems BetterBound.Problems.ThreeSat

namespace BetterBoundSubmission

theorem certificate : Certified ThreeSat.problem reference 22073383 1 :=
  reference_certified

end BetterBoundSubmission
