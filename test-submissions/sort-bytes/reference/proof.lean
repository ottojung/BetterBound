import BetterBound.Problems.SortBytes

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SortBytes.problem program 162932420 1 :=
  SortBytes.reference_certified

end Submission
