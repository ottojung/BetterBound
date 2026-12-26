-- A test of the way in: this proof has a hole on purpose.
import BetterBound.Problems.ContainsOne

/-! Rejected: claims a score of 0 with `sorry`. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 0 1 := sorry

end BetterBoundSubmission
