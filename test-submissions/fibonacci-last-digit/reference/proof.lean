import BetterBound.Problems.FibonacciLastDigit

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified FibonacciLastDigit.problem program 40972 1 :=
  FibonacciLastDigit.reference_certified

end Submission
