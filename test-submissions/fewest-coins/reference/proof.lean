import BetterBound.Problems.FewestCoins

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified FewestCoins.problem program 2306 1 :=
  FewestCoins.reference_certified

end Submission
