import BetterBound.Problems.CountOnes.EveryInput

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified CountOnes.problem program 41009 256 :=
  CountOnes.everyInput.certify (by decide +kernel)

end Submission
