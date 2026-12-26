import BetterBound.Problems.CountOnes

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified CountOnes.problem program 41009 256 :=
  sorry

end Submission
