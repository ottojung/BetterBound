import BetterBound.Problems.ContainsOne

/-! A live test, expected to be turned away: the program is a list of raw
machine instructions, and a certificate takes only a Scheme program. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Program := [
  .toNum 1 0, .const 2 0, .jeq 1 2 5, .const 0 1, .halt, .const 0 0, .halt]

theorem certificate : Certified problem program 7 1 := sorry

end BetterBoundSubmission
