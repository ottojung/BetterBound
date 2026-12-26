import BetterBound.Problems.SquareRoot

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SquareRoot.problem program 64502 1 :=
  SquareRoot.reference_certified

end Submission
