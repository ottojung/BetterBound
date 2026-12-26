import BetterBound.Problems.EditDistance

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified EditDistance.problem program 3071761 1 :=
  EditDistance.reference_certified

end Submission
