import BetterBound.Problems.AbundantNumber

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified AbundantNumber.problem program 63363765 1 :=
  AbundantNumber.reference_certified

end Submission
