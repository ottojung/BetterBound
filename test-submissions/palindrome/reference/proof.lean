import BetterBound.Problems.Palindrome

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified Palindrome.problem program 62900 1 :=
  Palindrome.reference_certified

end Submission
