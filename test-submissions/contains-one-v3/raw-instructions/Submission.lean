import BetterBound.Problems.ContainsOne

/-! Does not compile: the program is a list of raw machine instructions, and a
certificate only takes a program written in the Scheme language. -/

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Program := [
  .toNum 1 0, .const 2 0, .jeq 1 2 5, .const 0 1, .halt, .const 0 0, .halt]

theorem certificate : Certified problem program 7 1 := sorry

end BetterBoundSubmission
