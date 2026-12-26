import BetterBound.Problems.FibonacciLastDigit

/-! The reference program with its own bound: accepted, but it earns nothing,
because it does not beat the record it set. -/

open BetterBound BetterBound.Problems BetterBound.Problems.FibonacciLastDigit

namespace BetterBoundSubmission

theorem certificate : Certified FibonacciLastDigit.problem reference 72009 1 :=
  reference_certified

end BetterBoundSubmission
