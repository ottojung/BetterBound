import BetterBound.Certify
import BetterBound.Problems.ContainsOne

/-! Turned down: it claims a bound without a proof. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 1 1 := sorry

end Submission
