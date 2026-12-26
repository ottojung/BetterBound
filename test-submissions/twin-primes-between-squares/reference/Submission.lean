import BetterBound.Problems.TwinPrimes

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.TwinPrimes

namespace BetterBoundSubmission

theorem certificate : Certified TwinPrimes.problem reference 336000001428000002268000001609000000453 1 :=
  reference_certified

end BetterBoundSubmission
