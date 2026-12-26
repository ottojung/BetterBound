import BetterBound.Problems.LeapYear

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified LeapYear.problem program 27421 200 :=
  LeapYear.everyInput.certify (by decide +kernel)

end Submission
