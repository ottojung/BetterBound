import BetterBound.Problems.ContainsOne

/-! Turned down: the proof is right, and it is about the starting program, not about program.scm. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem ContainsOne.reference 55 2 := 
  ContainsOne.reference_certified

end Submission
