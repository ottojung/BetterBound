import BetterBound.Problems.Reach

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Reach.problem program 1380064 1 :=
  Reach.reference_certified

end Submission
