import BetterBound.Problems.ContainsOne

/-! A live test, expected to be accepted with 0 points: the Scheme reference
program with its own bound, 11, which does not beat the record of 11. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 11 1 := reference_certified

end BetterBoundSubmission
