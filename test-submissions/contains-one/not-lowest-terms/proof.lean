import BetterBound.Problems.ContainsOne

/-! Accepted: the verdict writes the bound in lowest terms. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 110 4 := 
  ContainsOne.reference_certified.weaken 110 4 (by decide) (by decide) (by decide)

end Submission
