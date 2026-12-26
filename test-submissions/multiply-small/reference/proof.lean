import BetterBound.Problems.MultiplySmall

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified MultiplySmall.problem program 18089 128 :=
  MultiplySmall.everyInput.certify (by decide +kernel)

end Submission
