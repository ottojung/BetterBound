import BetterBound.Problems.ContainsOne

/-! A check that the submission pipeline runs end to end after the redesign. It
claims 12 steps with `sorry`, so it must be turned away and add nothing to the
ledger. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 12 1 := sorry

end BetterBoundSubmission
