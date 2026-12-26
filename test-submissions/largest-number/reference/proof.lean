import BetterBound.Problems.LargestNumber

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified LargestNumber.problem program 51928 1 :=
  LargestNumber.reference_certified

end Submission
