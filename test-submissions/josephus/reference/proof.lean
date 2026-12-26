import BetterBound.Problems.Josephus

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Josephus.problem program 56853 1 :=
  Josephus.reference_certified

end Submission
