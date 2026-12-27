import BetterBound.Certify
import BetterBound.Problems.ContainsOne

/-! Does not compile: program.scm is not a program in the language. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 1 1 := sorry

end Submission
