import BetterBound.Problems.Prime

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Prime.problem program 879854574 1 :=
  Prime.reference_certified

end Submission
