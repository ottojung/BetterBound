import BetterBound.Problems.LookUp

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified LookUp.problem program 50928 1 :=
  LookUp.reference_certified

end Submission
