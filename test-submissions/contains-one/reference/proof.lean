import BetterBound.Problems.ContainsOne

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ContainsOne.problem program 55 2 :=
  ContainsOne.reference_certified

end Submission
