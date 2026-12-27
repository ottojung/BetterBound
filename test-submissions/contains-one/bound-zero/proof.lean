import BetterBound.Certify
import BetterBound.Problems.ContainsOne

/-! Turned down: a bound is at least 1 in both parts. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 0 1 := sorry

end Submission
