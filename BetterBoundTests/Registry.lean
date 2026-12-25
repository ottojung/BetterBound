import BetterBound.Registry
import BetterBound.Problems.ThreeSat
import BetterBound.Problems.EditDistance
import BetterBound.Problems.GridProduct
import BetterBound.Problems.ErdosStraus
import BetterBound.Problems.Reach
import BetterBound.Problems.FindWord
import BetterBound.Problems.Prime
import BetterBound.Problems.Multiply
import BetterBound.Problems.DivisibleByThree
import BetterBound.Problems.SortBits
import BetterBound.Problems.SortFour
import BetterBound.Problems.Goldbach
import BetterBound.Problems.ContainsOne
import BetterBound.Problems.SortBytes
import BetterBound.Problems.SortBytesLowMemory
import BetterBound.Problems.Palindrome
import BetterBound.Problems.BalancedBrackets
import BetterBound.Problems.BestTrade
import BetterBound.Problems.FibonacciLastDigit
import BetterBound.Problems.Josephus
import BetterBound.Problems.TakeAway
import BetterBound.Problems.SquareRoot
import BetterBound.Problems.FewestCoins
import BetterBound.Problems.Rule30
import BetterBound.Problems.AbundantNumber
import BetterBound.Problems.SumOfThreeSquares
import BetterBound.Problems.TwinPrimes
import BetterBound.Problems.ThreeInARow
import BetterBound.Problems.RepairBit
import BetterBound.Problems.ThreeFriends
import BetterBound.Problems.GreatestCommonDivisor
import BetterBound.Problems.LargestNumber
import BetterBound.Problems.LookUp
import BetterBound.Problems.RepeatedNumber
import BetterBound.Problems.RepeatedNumberInPlace
import BetterBound.Problems.CountInversions
import BetterBound.Listings
import BetterBound.Problems.CountOnes
import BetterBound.Problems.AddTwo
import BetterBound.Problems.LeapYear
import BetterBound.Problems.MiddleOfThree

/-!
# The registry agrees with the problems

For each problem, the facts the tools read from `BetterBound.Registry` match the
problem's Lean definition. Where the library proves a program at B₀, the test
checks that too; that is a fact about the library, not part of the problem's
entry.
-/

namespace BetterBoundTests.Registry

open BetterBound

/-- The registry entry for `contains-one`. -/
def containsOne : ProblemInfo := (findProblem? "contains-one").get (by decide +kernel)

-- The checker test (`scripts/test-checker.sh`) confirms that this name is the
-- constant submissions must use.
example : containsOne.problemConst = "BetterBound.Problems.ContainsOne.problem" := by decide
example : containsOne.module = "BetterBound.Problems.ContainsOne" := by decide
example : containsOne.sizeCap = Problems.ContainsOne.problem.sizeCap := rfl
example : Certified Problems.ContainsOne.problem Problems.ContainsOne.reference
    containsOne.b0num containsOne.b0den :=
  Problems.ContainsOne.reference_certified

/-- The registry entry for `sort-bytes`. -/
def sortBytes : ProblemInfo := (findProblem? "sort-bytes").get (by decide +kernel)

example : sortBytes.problemConst = "BetterBound.Problems.SortBytes.problem" := by decide
example : sortBytes.module = "BetterBound.Problems.SortBytes" := by decide
example : sortBytes.sizeCap = Problems.SortBytes.problem.sizeCap := rfl
example : Certified Problems.SortBytes.problem Problems.SortBytes.reference
    sortBytes.b0num sortBytes.b0den :=
  Problems.SortBytes.reference_certified

/-- The registry entry for `sort-bytes-low-memory`. -/
def sortBytesLowMemory : ProblemInfo := (findProblem? "sort-bytes-low-memory").get (by decide +kernel)

example : sortBytesLowMemory.problemConst = "BetterBound.Problems.SortBytesLowMemory.problem" := by
  decide
example : sortBytesLowMemory.module = "BetterBound.Problems.SortBytesLowMemory" := by decide
example : sortBytesLowMemory.sizeCap = Problems.SortBytesLowMemory.problem.sizeCap := rfl
example : Certified Problems.SortBytesLowMemory.problem Problems.SortBytes.reference
    sortBytesLowMemory.b0num sortBytesLowMemory.b0den :=
  Problems.SortBytesLowMemory.reference_certified

/-- The registry entry for `palindrome`. -/
def palindrome : ProblemInfo := (findProblem? "palindrome").get (by decide +kernel)

example : palindrome.problemConst = "BetterBound.Problems.Palindrome.problem" := by decide
example : palindrome.module = "BetterBound.Problems.Palindrome" := by decide
example : palindrome.sizeCap = Problems.Palindrome.problem.sizeCap := rfl
example : Certified Problems.Palindrome.problem Problems.Palindrome.reference
    palindrome.b0num palindrome.b0den :=
  Problems.Palindrome.reference_certified

/-- The registry entry for `balanced-brackets`. -/
def balancedBrackets : ProblemInfo := (findProblem? "balanced-brackets").get (by decide +kernel)

example : balancedBrackets.problemConst = "BetterBound.Problems.BalancedBrackets.problem" := by
  decide
example : balancedBrackets.module = "BetterBound.Problems.BalancedBrackets" := by decide
example : balancedBrackets.sizeCap = Problems.BalancedBrackets.problem.sizeCap := rfl
example : Certified Problems.BalancedBrackets.problem Problems.BalancedBrackets.reference
    balancedBrackets.b0num balancedBrackets.b0den :=
  Problems.BalancedBrackets.reference_certified

/-- The registry entry for `best-trade`. -/
def bestTrade : ProblemInfo := (findProblem? "best-trade").get (by decide +kernel)

example : bestTrade.problemConst = "BetterBound.Problems.BestTrade.problem" := by decide
example : bestTrade.module = "BetterBound.Problems.BestTrade" := by decide
example : bestTrade.sizeCap = Problems.BestTrade.problem.sizeCap := rfl
example : Certified Problems.BestTrade.problem Problems.BestTrade.reference
    bestTrade.b0num bestTrade.b0den :=
  Problems.BestTrade.reference_certified

/-- The registry entry for `fibonacci-last-digit`. -/
def fibonacciLastDigit : ProblemInfo :=
  (findProblem? "fibonacci-last-digit").get (by decide +kernel)

example : fibonacciLastDigit.problemConst = "BetterBound.Problems.FibonacciLastDigit.problem" := by
  decide
example : fibonacciLastDigit.module = "BetterBound.Problems.FibonacciLastDigit" := by decide
example : fibonacciLastDigit.sizeCap = Problems.FibonacciLastDigit.problem.sizeCap := rfl
example : Certified Problems.FibonacciLastDigit.problem Problems.FibonacciLastDigit.reference
    fibonacciLastDigit.b0num fibonacciLastDigit.b0den :=
  Problems.FibonacciLastDigit.reference_certified

/-- The registry entry for `josephus`. -/
def josephus : ProblemInfo := (findProblem? "josephus").get (by decide +kernel)

example : josephus.problemConst = "BetterBound.Problems.Josephus.problem" := by decide
example : josephus.module = "BetterBound.Problems.Josephus" := by decide
example : josephus.sizeCap = Problems.Josephus.problem.sizeCap := rfl
example : Certified Problems.Josephus.problem Problems.Josephus.reference
    josephus.b0num josephus.b0den :=
  Problems.Josephus.reference_certified

/-- The registry entry for `take-away`. -/
def takeAway : ProblemInfo := (findProblem? "take-away").get (by decide +kernel)

example : takeAway.problemConst = "BetterBound.Problems.TakeAway.problem" := by decide
example : takeAway.module = "BetterBound.Problems.TakeAway" := by decide
example : takeAway.sizeCap = Problems.TakeAway.problem.sizeCap := rfl
example : Certified Problems.TakeAway.problem Problems.TakeAway.reference
    takeAway.b0num takeAway.b0den :=
  Problems.TakeAway.reference_certified

/-- The registry entry for `square-root`. -/
def squareRoot : ProblemInfo := (findProblem? "square-root").get (by decide +kernel)

example : squareRoot.problemConst = "BetterBound.Problems.SquareRoot.problem" := by decide
example : squareRoot.module = "BetterBound.Problems.SquareRoot" := by decide
example : squareRoot.sizeCap = Problems.SquareRoot.problem.sizeCap := rfl
example : Certified Problems.SquareRoot.problem Problems.SquareRoot.reference
    squareRoot.b0num squareRoot.b0den :=
  Problems.SquareRoot.reference_certified

/-- The registry entry for `fewest-coins`. -/
def fewestCoins : ProblemInfo := (findProblem? "fewest-coins").get (by decide +kernel)

example : fewestCoins.problemConst = "BetterBound.Problems.FewestCoins.problem" := by decide
example : fewestCoins.module = "BetterBound.Problems.FewestCoins" := by decide
example : fewestCoins.sizeCap = Problems.FewestCoins.problem.sizeCap := rfl
example : Certified Problems.FewestCoins.problem Problems.FewestCoins.reference
    fewestCoins.b0num fewestCoins.b0den :=
  Problems.FewestCoins.reference_certified

/-- The registry entry for `rule-30`. -/
def rule30 : ProblemInfo := (findProblem? "rule-30").get (by decide +kernel)

example : rule30.problemConst = "BetterBound.Problems.Rule30.problem" := by decide
example : rule30.module = "BetterBound.Problems.Rule30" := by decide
example : rule30.sizeCap = Problems.Rule30.problem.sizeCap := rfl
example : Certified Problems.Rule30.problem Problems.Rule30.reference
    rule30.b0num rule30.b0den :=
  Problems.Rule30.reference_certified

/-- The registry entry for `abundant-number`. -/
def abundantNumber : ProblemInfo := (findProblem? "abundant-number").get (by decide +kernel)

example : abundantNumber.problemConst = "BetterBound.Problems.AbundantNumber.problem" := by decide
example : abundantNumber.module = "BetterBound.Problems.AbundantNumber" := by decide
example : abundantNumber.sizeCap = Problems.AbundantNumber.problem.sizeCap := rfl
example : Certified Problems.AbundantNumber.problem Problems.AbundantNumber.reference
    abundantNumber.b0num abundantNumber.b0den :=
  Problems.AbundantNumber.reference_certified

/-- The registry entry for `sum-of-three-squares`. -/
def sumOfThreeSquares : ProblemInfo := (findProblem? "sum-of-three-squares").get (by decide +kernel)

example : sumOfThreeSquares.problemConst = "BetterBound.Problems.SumOfThreeSquares.problem" := by
  decide
example : sumOfThreeSquares.module = "BetterBound.Problems.SumOfThreeSquares" := by decide
example : sumOfThreeSquares.sizeCap = Problems.SumOfThreeSquares.problem.sizeCap := rfl
example : Certified Problems.SumOfThreeSquares.problem Problems.SumOfThreeSquares.reference
    sumOfThreeSquares.b0num sumOfThreeSquares.b0den :=
  Problems.SumOfThreeSquares.reference_certified

/-- The registry entry for `twin-primes-between-squares`. -/
def twinPrimes : ProblemInfo := (findProblem? "twin-primes-between-squares").get (by decide +kernel)

example : twinPrimes.problemConst = "BetterBound.Problems.TwinPrimes.problem" := by decide
example : twinPrimes.module = "BetterBound.Problems.TwinPrimes" := by decide
example : twinPrimes.sizeCap = Problems.TwinPrimes.problem.sizeCap := rfl
example : Certified Problems.TwinPrimes.problem Problems.TwinPrimes.reference
    twinPrimes.b0num twinPrimes.b0den :=
  Problems.TwinPrimes.reference_certified

/-- The registry entry for `three-in-a-row`. -/
def threeInARow : ProblemInfo := (findProblem? "three-in-a-row").get (by decide +kernel)

example : threeInARow.problemConst = "BetterBound.Problems.ThreeInARow.problem" := by decide
example : threeInARow.module = "BetterBound.Problems.ThreeInARow" := by decide
example : threeInARow.sizeCap = Problems.ThreeInARow.problem.sizeCap := rfl
example : Certified Problems.ThreeInARow.problem Problems.ThreeInARow.reference
    threeInARow.b0num threeInARow.b0den :=
  Problems.ThreeInARow.reference_certified

/-- The registry entry for `repair-bit`. -/
def repairBit : ProblemInfo := (findProblem? "repair-bit").get (by decide +kernel)

example : repairBit.problemConst = "BetterBound.Problems.RepairBit.problem" := by decide
example : repairBit.module = "BetterBound.Problems.RepairBit" := by decide
example : repairBit.sizeCap = Problems.RepairBit.problem.sizeCap := rfl
example : Certified Problems.RepairBit.problem Problems.RepairBit.reference
    repairBit.b0num repairBit.b0den :=
  Problems.RepairBit.reference_certified

/-- The registry entry for `three-friends`. -/
def threeFriends : ProblemInfo := (findProblem? "three-friends").get (by decide +kernel)

example : threeFriends.problemConst = "BetterBound.Problems.ThreeFriends.problem" := by decide
example : threeFriends.module = "BetterBound.Problems.ThreeFriends" := by decide
example : threeFriends.sizeCap = Problems.ThreeFriends.problem.sizeCap := rfl
example : Certified Problems.ThreeFriends.problem Problems.ThreeFriends.reference
    threeFriends.b0num threeFriends.b0den :=
  Problems.ThreeFriends.reference_certified

/-- The registry entry for `greatest-common-divisor`. -/
def greatestCommonDivisor : ProblemInfo :=
  (findProblem? "greatest-common-divisor").get (by decide +kernel)

example : greatestCommonDivisor.problemConst = "BetterBound.Problems.GreatestCommonDivisor.problem" := by
  decide
example : greatestCommonDivisor.module = "BetterBound.Problems.GreatestCommonDivisor" := by decide
example : greatestCommonDivisor.sizeCap = Problems.GreatestCommonDivisor.problem.sizeCap := rfl
example : Certified Problems.GreatestCommonDivisor.problem Problems.GreatestCommonDivisor.reference
    greatestCommonDivisor.b0num greatestCommonDivisor.b0den :=
  Problems.GreatestCommonDivisor.reference_certified

/-- The registry entry for `largest-number`. -/
def largestNumber : ProblemInfo := (findProblem? "largest-number").get (by decide +kernel)

example : largestNumber.problemConst = "BetterBound.Problems.LargestNumber.problem" := by decide
example : largestNumber.module = "BetterBound.Problems.LargestNumber" := by decide
example : largestNumber.sizeCap = Problems.LargestNumber.problem.sizeCap := rfl
example : Certified Problems.LargestNumber.problem Problems.LargestNumber.reference
    largestNumber.b0num largestNumber.b0den :=
  Problems.LargestNumber.reference_certified

/-- The registry entry for `look-up`. -/
def lookUp : ProblemInfo := (findProblem? "look-up").get (by decide +kernel)

example : lookUp.problemConst = "BetterBound.Problems.LookUp.problem" := by decide
example : lookUp.module = "BetterBound.Problems.LookUp" := by decide
example : lookUp.sizeCap = Problems.LookUp.problem.sizeCap := rfl
example : Certified Problems.LookUp.problem Problems.LookUp.reference
    lookUp.b0num lookUp.b0den :=
  Problems.LookUp.reference_certified

/-- The registry entry for `repeated-number`. -/
def repeatedNumber : ProblemInfo := (findProblem? "repeated-number").get (by decide +kernel)

example : repeatedNumber.problemConst = "BetterBound.Problems.RepeatedNumber.problem" := by decide
example : repeatedNumber.module = "BetterBound.Problems.RepeatedNumber" := by decide
example : repeatedNumber.sizeCap = Problems.RepeatedNumber.problem.sizeCap := rfl
example : Certified Problems.RepeatedNumber.problem Problems.RepeatedNumber.reference
    repeatedNumber.b0num repeatedNumber.b0den :=
  Problems.RepeatedNumber.reference_certified

/-- The registry entry for `repeated-number-in-place`. -/
def repeatedNumberInPlace : ProblemInfo :=
  (findProblem? "repeated-number-in-place").get (by decide +kernel)

example : repeatedNumberInPlace.problemConst = "BetterBound.Problems.RepeatedNumberInPlace.problem" := by
  decide
example : repeatedNumberInPlace.module = "BetterBound.Problems.RepeatedNumberInPlace" := by decide
example : repeatedNumberInPlace.sizeCap = Problems.RepeatedNumberInPlace.problem.sizeCap := rfl
example : Certified Problems.RepeatedNumberInPlace.problem Problems.RepeatedNumber.reference
    repeatedNumberInPlace.b0num repeatedNumberInPlace.b0den :=
  Problems.RepeatedNumberInPlace.reference_certified

/-- The registry entry for `count-inversions`. -/
def countInversions : ProblemInfo := (findProblem? "count-inversions").get (by decide +kernel)

example : countInversions.problemConst = "BetterBound.Problems.CountInversions.problem" := by decide
example : countInversions.module = "BetterBound.Problems.CountInversions" := by decide
example : countInversions.sizeCap = Problems.CountInversions.problem.sizeCap := rfl
example : Certified Problems.CountInversions.problem Problems.CountInversions.reference
    countInversions.b0num countInversions.b0den :=
  Problems.CountInversions.reference_certified

/-- The registry entry for `goldbach`. -/
def goldbach : ProblemInfo := (findProblem? "goldbach").get (by decide +kernel)

example : goldbach.problemConst = "BetterBound.Problems.Goldbach.problem" := by decide
example : goldbach.module = "BetterBound.Problems.Goldbach" := by decide
example : goldbach.sizeCap = Problems.Goldbach.problem.sizeCap := rfl
example : Certified Problems.Goldbach.problem Problems.Goldbach.reference
    goldbach.b0num goldbach.b0den :=
  Problems.Goldbach.reference_certified

/-- The registry entry for `sort-four`. -/
def sortFour : ProblemInfo := (findProblem? "sort-four").get (by decide +kernel)

example : sortFour.problemConst = "BetterBound.Problems.SortFour.problem" := by decide
example : sortFour.module = "BetterBound.Problems.SortFour" := by decide
example : sortFour.sizeCap = Problems.SortFour.problem.sizeCap := rfl
example : Certified Problems.SortFour.problem Problems.SortFour.reference
    sortFour.b0num sortFour.b0den :=
  Problems.SortFour.reference_certified

/-- The registry entry for `sort-bits`. -/
def sortBits : ProblemInfo := (findProblem? "sort-bits").get (by decide +kernel)

example : sortBits.problemConst = "BetterBound.Problems.SortBits.problem" := by decide
example : sortBits.module = "BetterBound.Problems.SortBits" := by decide
example : sortBits.sizeCap = Problems.SortBits.problem.sizeCap := rfl
example : Certified Problems.SortBits.problem Problems.SortBits.reference
    sortBits.b0num sortBits.b0den :=
  Problems.SortBits.reference_certified

/-- The registry entry for `divisible-by-three`. -/
def divisibleByThree : ProblemInfo := (findProblem? "divisible-by-three").get (by decide +kernel)

example : divisibleByThree.problemConst = "BetterBound.Problems.DivisibleByThree.problem" := by decide
example : divisibleByThree.module = "BetterBound.Problems.DivisibleByThree" := by decide
example : divisibleByThree.sizeCap = Problems.DivisibleByThree.problem.sizeCap := rfl
example : Certified Problems.DivisibleByThree.problem Problems.DivisibleByThree.reference
    divisibleByThree.b0num divisibleByThree.b0den :=
  Problems.DivisibleByThree.reference_certified

/-- The registry entry for `multiply`. -/
def multiply : ProblemInfo := (findProblem? "multiply").get (by decide +kernel)

example : multiply.problemConst = "BetterBound.Problems.Multiply.problem" := by decide
example : multiply.module = "BetterBound.Problems.Multiply" := by decide
example : multiply.sizeCap = Problems.Multiply.problem.sizeCap := rfl
example : Certified Problems.Multiply.problem Problems.Multiply.reference
    multiply.b0num multiply.b0den :=
  Problems.Multiply.reference_certified

/-- The registry entry for `prime`. -/
def prime : ProblemInfo := (findProblem? "prime").get (by decide +kernel)

example : prime.problemConst = "BetterBound.Problems.Prime.problem" := by decide
example : prime.module = "BetterBound.Problems.Prime" := by decide
example : prime.sizeCap = Problems.Prime.problem.sizeCap := rfl
example : Certified Problems.Prime.problem Problems.Prime.reference
    prime.b0num prime.b0den :=
  Problems.Prime.reference_certified

/-- The registry entry for `find-word`. -/
def findWord : ProblemInfo := (findProblem? "find-word").get (by decide +kernel)

example : findWord.problemConst = "BetterBound.Problems.FindWord.problem" := by decide
example : findWord.module = "BetterBound.Problems.FindWord" := by decide
example : findWord.sizeCap = Problems.FindWord.problem.sizeCap := rfl
example : Certified Problems.FindWord.problem Problems.FindWord.reference
    findWord.b0num findWord.b0den :=
  Problems.FindWord.reference_certified

/-- The registry entry for `reach`. -/
def reach : ProblemInfo := (findProblem? "reach").get (by decide +kernel)

example : reach.problemConst = "BetterBound.Problems.Reach.problem" := by decide
example : reach.module = "BetterBound.Problems.Reach" := by decide
example : reach.sizeCap = Problems.Reach.problem.sizeCap := rfl
example : Certified Problems.Reach.problem Problems.Reach.reference
    reach.b0num reach.b0den :=
  Problems.Reach.reference_certified

/-- The registry entry for `erdos-straus`. -/
def erdosStraus : ProblemInfo := (findProblem? "erdos-straus").get (by decide +kernel)

example : erdosStraus.problemConst = "BetterBound.Problems.ErdosStraus.problem" := by decide
example : erdosStraus.module = "BetterBound.Problems.ErdosStraus" := by decide
example : erdosStraus.sizeCap = Problems.ErdosStraus.problem.sizeCap := rfl
example : Certified Problems.ErdosStraus.problem Problems.ErdosStraus.reference
    erdosStraus.b0num erdosStraus.b0den :=
  Problems.ErdosStraus.reference_certified

/-- The registry entry for `grid-product`. -/
def gridProduct : ProblemInfo := (findProblem? "grid-product").get (by decide +kernel)

example : gridProduct.problemConst = "BetterBound.Problems.GridProduct.problem" := by decide
example : gridProduct.module = "BetterBound.Problems.GridProduct" := by decide
example : gridProduct.sizeCap = Problems.GridProduct.problem.sizeCap := rfl
example : Certified Problems.GridProduct.problem Problems.GridProduct.reference
    gridProduct.b0num gridProduct.b0den :=
  Problems.GridProduct.reference_certified

/-- The registry entry for `edit-distance`. -/
def editDistance : ProblemInfo := (findProblem? "edit-distance").get (by decide +kernel)

example : editDistance.problemConst = "BetterBound.Problems.EditDistance.problem" := by decide
example : editDistance.module = "BetterBound.Problems.EditDistance" := by decide
example : editDistance.sizeCap = Problems.EditDistance.problem.sizeCap := rfl
example : Certified Problems.EditDistance.problem Problems.EditDistance.reference
    editDistance.b0num editDistance.b0den :=
  Problems.EditDistance.reference_certified

/-- The registry entry for `three-sat`. -/
def threeSat : ProblemInfo := (findProblem? "three-sat").get (by decide +kernel)

example : threeSat.problemConst = "BetterBound.Problems.ThreeSat.problem" := by decide
example : threeSat.module = "BetterBound.Problems.ThreeSat" := by decide
example : threeSat.sizeCap = Problems.ThreeSat.problem.sizeCap := rfl
example : Certified Problems.ThreeSat.problem Problems.ThreeSat.reference
    threeSat.b0num threeSat.b0den :=
  Problems.ThreeSat.reference_certified

/-- The registry entry for `count-ones`. -/
def countOnes : ProblemInfo := (findProblem? "count-ones").get (by decide +kernel)

example : countOnes.problemConst = "BetterBound.Problems.CountOnes.problem" := by decide
example : countOnes.module = "BetterBound.Problems.CountOnes" := by decide
example : countOnes.sizeCap = Problems.CountOnes.problem.sizeCap := rfl
example : Certified Problems.CountOnes.problem Problems.CountOnes.reference
    countOnes.b0num countOnes.b0den :=
  Problems.CountOnes.reference_certified

/-- The registry entry for `add-two`. -/
def addTwo : ProblemInfo := (findProblem? "add-two").get (by decide +kernel)

example : addTwo.problemConst = "BetterBound.Problems.AddTwo.problem" := by decide
example : addTwo.module = "BetterBound.Problems.AddTwo" := by decide
example : addTwo.sizeCap = Problems.AddTwo.problem.sizeCap := rfl
example : Certified Problems.AddTwo.problem Problems.AddTwo.reference
    addTwo.b0num addTwo.b0den :=
  Problems.AddTwo.reference_certified

/-- The registry entry for `leap-year`. -/
def leapYear : ProblemInfo := (findProblem? "leap-year").get (by decide +kernel)

example : leapYear.problemConst = "BetterBound.Problems.LeapYear.problem" := by decide
example : leapYear.module = "BetterBound.Problems.LeapYear" := by decide
example : leapYear.sizeCap = Problems.LeapYear.problem.sizeCap := rfl
example : Certified Problems.LeapYear.problem Problems.LeapYear.reference
    leapYear.b0num leapYear.b0den :=
  Problems.LeapYear.reference_certified

/-- The registry entry for `middle-of-three`. -/
def middleOfThree : ProblemInfo := (findProblem? "middle-of-three").get (by decide +kernel)

example : middleOfThree.problemConst = "BetterBound.Problems.MiddleOfThree.problem" := by decide
example : middleOfThree.module = "BetterBound.Problems.MiddleOfThree" := by decide
example : middleOfThree.sizeCap = Problems.MiddleOfThree.problem.sizeCap := rfl
example : Certified Problems.MiddleOfThree.problem Problems.MiddleOfThree.reference
    middleOfThree.b0num middleOfThree.b0den :=
  Problems.MiddleOfThree.reference_certified

-- These are all the problems, and each one's reference program is certified at
-- its registry B₀ above (`$id-5198616055601012`).
example : problems.map (·.id) = ["contains-one", "sort-bytes", "sort-bytes-low-memory",
  "palindrome", "balanced-brackets", "best-trade", "fibonacci-last-digit", "josephus",
  "take-away", "square-root", "fewest-coins", "rule-30", "abundant-number",
  "sum-of-three-squares", "twin-primes-between-squares", "three-in-a-row", "repair-bit", "three-friends",
  "greatest-common-divisor", "largest-number", "look-up", "repeated-number",
  "repeated-number-in-place", "count-inversions", "goldbach", "sort-four", "sort-bits",
  "divisible-by-three", "multiply", "prime", "find-word", "reach", "erdos-straus",
  "grid-product", "edit-distance", "three-sat", "count-ones",
  "add-two", "leap-year", "middle-of-three"] := by decide +kernel

/-! ## Problems that take a program without a proof

The registry's number of inputs is that of the listing the checker runs, and the
listing covers the problem under the name that `bb-prove` uses. -/

example : problems.filterMap (fun p => if p.inputsRun = 0 then none else some (p.id, p.inputsRun))
    = listings.map (fun l => (l.1, l.2.count)) := by decide +kernel

example : Problems.ThreeInARow.listing.Covers Problems.ThreeInARow.problem := Problems.ThreeInARow.everyInput
example : Problems.RepairBit.listing.Covers Problems.RepairBit.problem := Problems.RepairBit.everyInput
example : Problems.SortFour.listing.Covers Problems.SortFour.problem := Problems.SortFour.everyInput
example : Problems.CountOnes.listing.Covers Problems.CountOnes.problem := Problems.CountOnes.everyInput
example : Problems.AddTwo.listing.Covers Problems.AddTwo.problem := Problems.AddTwo.everyInput
example : Problems.LeapYear.listing.Covers Problems.LeapYear.problem := Problems.LeapYear.everyInput
example : Problems.MiddleOfThree.listing.Covers Problems.MiddleOfThree.problem := Problems.MiddleOfThree.everyInput

end BetterBoundTests.Registry
