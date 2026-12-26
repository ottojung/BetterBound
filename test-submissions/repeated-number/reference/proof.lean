import BetterBound.Problems.RepeatedNumber

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified RepeatedNumber.problem program 520100 1 :=
  RepeatedNumber.reference_certified

end Submission
