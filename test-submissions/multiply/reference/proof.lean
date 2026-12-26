import BetterBound.Problems.Multiply

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Multiply.problem program 64233 1 :=
  Multiply.reference_certified

end Submission
