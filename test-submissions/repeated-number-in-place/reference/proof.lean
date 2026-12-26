import BetterBound.Problems.RepeatedNumberInPlace

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified RepeatedNumberInPlace.problem program 520100 1 :=
  RepeatedNumberInPlace.reference_certified

end Submission
