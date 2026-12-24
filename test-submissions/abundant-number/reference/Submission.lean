import BetterBound.Problems.AbundantNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because 2000220015 does not beat the record of 2000220015. -/

open BetterBound BetterBound.Problems.AbundantNumber

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 2000220015 1 := reference_certified

end BetterBoundSubmission
