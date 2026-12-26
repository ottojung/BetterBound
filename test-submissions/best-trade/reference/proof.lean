import BetterBound.Problems.BestTrade

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified BestTrade.problem program 73001876 1 :=
  BestTrade.reference_certified

end Submission
