import BetterBound.Problems.CountOnes.Task

/-! Written by `scripts/problem-facts.lean` from the problems' own files. Do not change it by hand. -/

namespace BetterBound

/-- The problems whose every input can be run, each with its inputs and answers. -/
def listings : List (String × Listing) := [
  ("count-ones", BetterBound.Problems.CountOnes.listing)]

end BetterBound
