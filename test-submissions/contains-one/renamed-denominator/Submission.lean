import BetterBound.Problems.ContainsOne

/-! Rejected: the denominator reads as 10 and means 1, so the certificate reads as the
bound 13/10 and proves the bound 13/1. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

abbrev ten : OfNat Nat (nat_lit 10) := ⟨1⟩

theorem certificate :
    Certified problem reference 13 (@OfNat.ofNat Nat (nat_lit 10) ten) := reference_certified

end BetterBoundSubmission
