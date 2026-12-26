import BetterBound.Problems.ThreeInARow.Task
import BetterBound.Problems.RepairBit.Task
import BetterBound.Problems.SortFour.Task
import BetterBound.Problems.CountOnes.Task
import BetterBound.Problems.AddTwo.Task
import BetterBound.Problems.LeapYear.Task
import BetterBound.Problems.MiddleOfThree.Task

/-! Written by `scripts/problem-facts.lean` from the problems' own files. Do not change it by hand. -/

namespace BetterBound

/-- The problems whose every input can be run, each with its inputs and answers. -/
def listings : List (String × Listing) := [
  ("three-in-a-row", BetterBound.Problems.ThreeInARow.listing),
  ("repair-bit", BetterBound.Problems.RepairBit.listing),
  ("sort-four", BetterBound.Problems.SortFour.listing),
  ("count-ones", BetterBound.Problems.CountOnes.listing),
  ("add-two", BetterBound.Problems.AddTwo.listing),
  ("leap-year", BetterBound.Problems.LeapYear.listing),
  ("middle-of-three", BetterBound.Problems.MiddleOfThree.listing)]

end BetterBound
