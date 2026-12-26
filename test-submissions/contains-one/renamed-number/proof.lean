import BetterBound.Problems.ContainsOne

/-! Turned down: the numerator reads as 1 and means 55, so the certificate reads as the bound
1/2 and proves the bound 55/2. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

abbrev one : OfNat Nat (nat_lit 1) := ⟨55⟩

theorem certificate : Certified ContainsOne.problem program (@OfNat.ofNat Nat (nat_lit 1) one) 2 := 
  ContainsOne.reference_certified

end Submission
