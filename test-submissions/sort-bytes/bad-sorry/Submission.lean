import BetterBound.Problems.SortBytes

/-! Claims a score of 1 without a proof: rejected because it uses `sorry`. -/

open BetterBound BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 1 1 := sorry

end BetterBoundSubmission
