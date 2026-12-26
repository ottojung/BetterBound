import BetterBound.Problems.ErdosStraus

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified ErdosStraus.problem program 5691991185979237 1 :=
  ErdosStraus.reference_certified

end Submission
