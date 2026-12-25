import BetterBound.Problems.Certify
import BetterBound.Problems.ContainsOne

/-! Rejected: the bound is true, and its denominator is 7. With free denominators, the
points in a ledger would need longer and longer numbers. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

theorem certificate : Certified problem reference 91 7 :=
  reference_certified.rewrite 91 7 (by decide) (by decide) (by decide)

end BetterBoundSubmission
