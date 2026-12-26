import BetterBound.Problems.ContainsOne

/-! Rejected: the numeral 1 is given the meaning 13, so the certificate reads as the bound
1 and proves the bound 13. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

abbrev one : OfNat Nat (nat_lit 1) := ⟨13⟩

theorem certificate :
    Certified problem reference (@OfNat.ofNat Nat (nat_lit 1) one) 1 := reference_certified

end BetterBoundSubmission
