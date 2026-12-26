import BetterBound.Problems.LargestNumber

/-! The reference program with its own bound: accepted, but it earns nothing,
because 1098030 does not beat the record of 1098030. -/

open BetterBound BetterBound.Problems BetterBound.Problems.LargestNumber

namespace BetterBoundSubmission

theorem certificate : Certified LargestNumber.problem reference 1098030 1 :=
  reference_certified

end BetterBoundSubmission
