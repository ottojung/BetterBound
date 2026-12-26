import BetterBound.Problems.ThreeFriends

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ThreeFriends.problem program 206659 1 :=
  ThreeFriends.reference_certified

end Submission
