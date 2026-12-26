import BetterBound.Problems.SortBits

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SortBits.problem program 87917980 1 :=
  SortBits.reference_certified

end Submission
