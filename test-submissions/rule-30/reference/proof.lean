import BetterBound.Problems.Rule30

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Rule30.problem program 4303158311624 1 :=
  Rule30.reference_certified

end Submission
