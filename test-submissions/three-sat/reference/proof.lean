import BetterBound.Problems.ThreeSat

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ThreeSat.problem program 2400658 1 :=
  ThreeSat.reference_certified

end Submission
