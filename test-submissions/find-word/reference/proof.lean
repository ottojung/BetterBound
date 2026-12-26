import BetterBound.Problems.FindWord

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified FindWord.problem program 828456 1 :=
  FindWord.reference_certified

end Submission
