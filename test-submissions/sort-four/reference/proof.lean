import BetterBound.Problems.SortFour

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SortFour.problem program 185 2 :=
  SortFour.everyInput.certify (by decide +kernel)

end Submission
