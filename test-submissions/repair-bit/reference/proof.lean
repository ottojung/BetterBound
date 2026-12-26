import BetterBound.Problems.RepairBit

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified RepairBit.problem program 983 8 :=
  RepairBit.everyInput.certify (by decide +kernel)

end Submission
