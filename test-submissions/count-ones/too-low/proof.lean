import BetterBound.Problems.CountOnes.EveryInput

/-! Does not compile: the program takes 41,009 steps on all 256 inputs together, one more
than this claims. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified CountOnes.problem program 41008 256 := 
  CountOnes.everyInput.certify (by decide +kernel)

end Submission
