import BetterBound.Problems.ThreeFriends

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.ThreeFriends

namespace BetterBoundSubmission

theorem certificate : Certified ThreeFriends.problem reference 329144 1 :=
  reference_certified

end BetterBoundSubmission
