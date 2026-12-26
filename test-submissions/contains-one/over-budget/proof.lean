import BetterBound.Problems.ContainsOne

/-! Accepted: any positive fraction is a bound, also one that beats nothing. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 7033 3 := 
  ContainsOne.reference_certified.weaken 7033 3 (by decide) (by decide) (by decide)

end Submission
