import BetterBound.Problems.SortBytesLowMemory

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SortBytesLowMemory.problem program 162932420 1 :=
  SortBytesLowMemory.reference_certified

end Submission
