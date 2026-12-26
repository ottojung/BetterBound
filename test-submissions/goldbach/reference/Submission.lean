import BetterBound.Problems.Goldbach

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Goldbach

namespace BetterBoundSubmission

theorem certificate : Certified Goldbach.problem reference 288000000001236000000002020000000001494000000000448 1 :=
  reference_certified

end BetterBoundSubmission
