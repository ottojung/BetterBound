import BetterBound.Problems.GridProduct

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified GridProduct.problem program 1385148 1 :=
  GridProduct.reference_certified

end Submission
