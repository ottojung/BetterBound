import BetterBound.Problems.TwinPrimes

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified TwinPrimes.problem program 26576884887180322482023131034105 1 :=
  TwinPrimes.reference_certified

end Submission
