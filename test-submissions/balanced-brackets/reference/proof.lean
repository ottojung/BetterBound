import BetterBound.Problems.BalancedBrackets

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified BalancedBrackets.problem program 56885 1 :=
  BalancedBrackets.reference_certified

end Submission
