import BetterBound.Problems.ThreeInARow

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ThreeInARow.problem program 15869 256 :=
  ThreeInARow.everyInput.certify (by decide +kernel)

end Submission
