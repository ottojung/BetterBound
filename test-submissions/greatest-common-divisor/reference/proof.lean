import BetterBound.Problems.GreatestCommonDivisor

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified GreatestCommonDivisor.problem program 3650 1 :=
  GreatestCommonDivisor.reference_certified

end Submission
