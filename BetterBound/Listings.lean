import BetterBound.Problems.ThreeInARow.Task
import BetterBound.Problems.RepairBit.Task
import BetterBound.Problems.SortFour.Task
import BetterBound.Problems.CountOnes.Task
import BetterBound.Problems.AddTwo.Task
import BetterBound.Problems.LeapYear.Task
import BetterBound.Problems.MiddleOfThree.Task

/-!
# The problems whose every input can be run

The inputs and answers of each problem that takes a program without a proof, in the
registry's order. The tool `bb-prove` runs programs on them. The test library checks
that this list agrees with `ProblemInfo.inputsRun`.
-/

namespace BetterBound

def listings : List (String × Listing) :=
  [("three-in-a-row", Problems.ThreeInARow.listing),
   ("repair-bit", Problems.RepairBit.listing),
   ("sort-four", Problems.SortFour.listing),
   ("count-ones", Problems.CountOnes.listing),
   ("add-two", Problems.AddTwo.listing),
   ("leap-year", Problems.LeapYear.listing),
   ("middle-of-three", Problems.MiddleOfThree.listing)]

end BetterBound
