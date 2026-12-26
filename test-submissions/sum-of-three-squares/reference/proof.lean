import BetterBound.Problems.SumOfThreeSquares

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SumOfThreeSquares.problem program 1443220567657460 1 :=
  SumOfThreeSquares.reference_certified

end Submission
