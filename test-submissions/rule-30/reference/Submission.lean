import BetterBound.Problems.Rule30

/-! The reference program with its own bound: accepted, but it earns nothing,
because 5200580030 does not beat the record of 5200580030. -/

open BetterBound BetterBound.Problems.Rule30

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 5200580030 1 := reference_certified

end BetterBoundSubmission
