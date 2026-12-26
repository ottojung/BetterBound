import BetterBound.Problems.Goldbach

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Goldbach.problem program 8859760670084051382054705755828454731622 1 :=
  Goldbach.reference_certified

end Submission
