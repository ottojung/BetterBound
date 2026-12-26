import BetterBound.Problems.FindWord

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.FindWord

namespace BetterBoundSubmission

theorem certificate : Certified FindWord.problem reference 170182 1 :=
  reference_certified

end BetterBoundSubmission
