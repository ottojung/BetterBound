import BetterBound.Problems.TakeAway

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified TakeAway.problem program 29972 1 :=
  TakeAway.reference_certified

end Submission
