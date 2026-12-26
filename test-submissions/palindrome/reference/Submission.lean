import BetterBound.Problems.Palindrome

/-! The reference program with its own bound: accepted, but it earns nothing,
because 9010 does not beat the record of 9010. -/

open BetterBound BetterBound.Problems BetterBound.Problems.Palindrome

namespace BetterBoundSubmission

theorem certificate : Certified Palindrome.problem reference 9010 1 :=
  reference_certified

end BetterBoundSubmission
