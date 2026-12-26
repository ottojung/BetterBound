import BetterBound.Problems.DivisibleByThree

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified DivisibleByThree.problem program 6002 1 :=
  DivisibleByThree.reference_certified

end Submission
