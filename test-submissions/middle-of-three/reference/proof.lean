import BetterBound.Problems.MiddleOfThree

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified MiddleOfThree.problem program 141 4 :=
  MiddleOfThree.everyInput.certify (by decide +kernel)

end Submission
