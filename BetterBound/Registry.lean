/-!
# The list of problems

Facts about each problem that the checking and recording tools need,
kept in a file without Mathlib so that those tools stay small. The test library
checks that each entry agrees with the problem's Lean definition, so the two
cannot drift apart.
-/

namespace BetterBound

/-- What the tools need to know about one problem. -/
structure ProblemInfo where
  /-- The identifier used in submission paths, such as `contains-one`. -/
  id : String
  /-- A short title for the website. -/
  title : String
  /-- One paragraph for the website. -/
  summary : String
  /-- The full name of the problem's `Problem` constant. -/
  problemConst : String
  /-- The full name of the module that defines it. -/
  module : String
  /-- The starting record B₀, as numerator and denominator. Every problem
  declares it; the website says in words where each one comes from. -/
  b0num : Nat
  b0den : Nat
  /-- The size cap P in bytes. -/
  sizeCap : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- How many inputs the checker runs a program on when it is submitted without a
  proof (`BetterBound.EveryInput`): all of them. 0 means that a submission needs a
  proof, because there are too many inputs to run. -/
  inputsRun : Nat
  /-- An input written in R5RS, and what a program prints for it with `write`,
  for the comment at the top of a program's Scheme file. -/
  sampleInput : String
  sampleAnswer : String

/-- Every problem. -/
def problems : List ProblemInfo := [
  { id := "contains-one"
    title := "Does a bit string contain a 1?"
    summary := "The program takes a vector of bits and returns 1 if some bit is \
      1, and 0 otherwise. A vector of length n has probability 1/2^(2n+1): its \
      length is n with probability 1/2^(n+1), and all vectors of one length \
      are equally likely."
    problemConst := "BetterBound.Problems.ContainsOne.problem"
    module := "BetterBound.Problems.ContainsOne"
    b0num := 13
    b0den := 1
    sizeCap := 10240
    budget := 100000
    inputsRun := 0
    sampleInput := "(vector 0 1 0)"
    sampleAnswer := "1" },
  { id := "sort-bytes"
    title := "Sort a list of bytes"
    summary := "The program takes a vector holding a list of bytes, one after \
      another, each 8 bits with the least significant bit first. It returns a \
      vector, which may be the input vector itself, holding the same bytes \
      from the smallest value to the largest. Lists have 1,000 bytes on \
      average: the length is n with probability (1/1001) * (1000/1001)^n, and \
      every list of that length is equally likely."
    problemConst := "BetterBound.Problems.SortBytes.problem"
    module := "BetterBound.Problems.SortBytes"
    b0num := 310155014
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "sort-bytes-low-memory"
    title := "Sort a list of bytes with little extra memory"
    summary := "The program takes a vector holding a list of bytes, one after \
      another, each 8 bits with the least significant bit first. It returns a \
      vector, which may be the input vector itself, holding the same bytes \
      from the smallest value to the largest. On a list of n bytes it uses at \
      most 64 * (d + 1) of extra memory, where d is the number of binary digits \
      of n: 704 for a list of 1,000 bytes. The vectors it makes count, with one more for each vector, and so does \
      room in each of its variables for the longest number that any of them holds. The \
      input vector's own cells do not. \
      Lists have 1,000 bytes on average: the length is n with probability \
      (1/1001) * (1000/1001)^n, and every list of that length is equally likely."
    problemConst := "BetterBound.Problems.SortBytesLowMemory.problem"
    module := "BetterBound.Problems.SortBytesLowMemory"
    b0num := 310155014
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "palindrome"
    title := "Does a row read the same both ways?"
    summary := "The program takes a vector of bits and returns 1 if it equals itself \
      read backwards, and 0 otherwise. The vector has 2n bits, where n has probability \
      (1/501) * (500/501)^n, so 1,000 bits on average. With probability 1/2 it is any \
      vector of that length, all equally likely. Otherwise its first n bits are any n \
      bits, all equally likely, and its last n bits repeat them backwards."
    problemConst := "BetterBound.Problems.Palindrome.problem"
    module := "BetterBound.Problems.Palindrome"
    b0num := 9010
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 1 1 0)"
    sampleAnswer := "1" },
  { id := "balanced-brackets"
    title := "Are the brackets balanced?"
    summary := "The program takes a vector of bits that stands for a row of brackets, 1 \
      for ( and 0 for ). It returns 1 if the row is balanced, so that every bracket has \
      its partner, as in (()()), and 0 otherwise. The empty row is balanced. Rows have \
      1,000 brackets on average: the length is n with probability (1/1001) * \
      (1000/1001)^n, and all of one length are equally likely."
    problemConst := "BetterBound.Problems.BalancedBrackets.problem"
    module := "BetterBound.Problems.BalancedBrackets"
    b0num := 9013
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 0 0)"
    sampleAnswer := "1" },
  { id := "best-trade"
    title := "What was the best trade?"
    summary := "A price goes up or down by 1 every day. The program takes a vector of \
      bits, one for each day, 1 for up and 0 for down. It returns the most that one \
      purchase and one later sale could have gained: the largest total change over some \
      days in a row, or 0 if no days in a row have a positive total. Vectors have 1,000 \
      days on average: the length is n with probability (1/1001) * (1000/1001)^n, and \
      all of one length are equally likely."
    problemConst := "BetterBound.Problems.BestTrade.problem"
    module := "BetterBound.Problems.BestTrade"
    b0num := 10016010
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 0 1 1 0)"
    sampleAnswer := "2" },
  { id := "fibonacci-last-digit"
    title := "What digit does a Fibonacci number end in?"
    summary := "The Fibonacci numbers start with 0 and 1, and each one after that is \
      the sum of the two before it: 0, 1, 1, 2, 3, 5, 8, 13. The program takes a whole \
      number n, 0 or more, and returns the last decimal digit of the n-th one, counting \
      from 0. The mean of n is 1,000: n has probability (1/1001) * (1000/1001)^n."
    problemConst := "BetterBound.Problems.FibonacciLastDigit.problem"
    module := "BetterBound.Problems.FibonacciLastDigit"
    b0num := 72009
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "7"
    sampleAnswer := "3" },
  { id := "josephus"
    title := "Who is left in the circle?"
    summary := "People numbered 1, 2, ..., n stand in a circle. Going round from person \
      1, every second person who is still there steps out: 2, 4, 6 and so on, until one \
      person is left. The program takes n, 1 or more, and returns the number of the last \
      person. The mean of n is 1,000: x + 1 people have probability (1/1000) * \
      (999/1000)^x."
    problemConst := "BetterBound.Problems.Josephus.problem"
    module := "BetterBound.Problems.Josephus"
    b0num := 7998
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "5"
    sampleAnswer := "3" },
  { id := "take-away"
    title := "Can the first player win?"
    summary := "Two players take turns to take 1, 3 or 4 stones from a pile, and \
      whoever takes the last stone wins. The program takes the number of stones n, 0 or \
      more, and returns 1 if the player who moves first can always win, and 0 otherwise. \
      With no stones the first player has already lost. The mean of n is 1,000: n has \
      probability (1/1001) * (1000/1001)^n."
    problemConst := "BetterBound.Problems.TakeAway.problem"
    module := "BetterBound.Problems.TakeAway"
    b0num := 14009
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "7"
    sampleAnswer := "0" },
  { id := "square-root"
    title := "What is the square root, rounded down?"
    summary := "The program takes a whole number n, 0 or more, and returns the largest \
      whole number r with r * r at most n. The mean of n is 1,000,000: n has probability \
      (1/1000001) * (1000000/1000001)^n."
    problemConst := "BetterBound.Problems.SquareRoot.problem"
    module := "BetterBound.Problems.SquareRoot"
    b0num := 14000012
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "20"
    sampleAnswer := "4" },
  { id := "fewest-coins"
    title := "How few coins make this amount?"
    summary := "The program takes an amount of n cents, 0 or more, and returns the \
      smallest number of coins that add up to it exactly, with coins of 1, 5, 10 and 25 \
      cents and as many of each as needed. The mean of n is 1,000: n has probability \
      (1/1001) * (1000/1001)^n."
    problemConst := "BetterBound.Problems.FewestCoins.problem"
    module := "BetterBound.Problems.FewestCoins"
    b0num := 5800
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "30"
    sampleAnswer := "2" },
  { id := "rule-30"
    title := "Is the middle cell black?"
    summary := "An endless line of cells starts all white, apart from one black cell. \
      At each step every cell gets a new colour from the old colours: it turns black if \
      exactly one of these is true: its left neighbour is black; it or its right \
      neighbour is black. This is Stephen Wolfram's Rule 30. The program takes a number \
      of steps n, 0 or more, and returns 1 if the cell that was black at the start is \
      black after n steps, and 0 otherwise. The mean of n is 100,000: n has probability \
      (1/100001) * (100000/100001)^n."
    problemConst := "BetterBound.Problems.Rule30.problem"
    module := "BetterBound.Problems.Rule30"
    b0num := 520005800030
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "3"
    sampleAnswer := "1" },
  { id := "abundant-number"
    title := "Is this number abundant?"
    summary := "A number is abundant if the smaller numbers that divide it add up to \
      more than the number itself. The first one is 12, because 1 + 2 + 3 + 4 + 6 = 16. \
      The program takes a whole number n, 0 or more, and returns 1 if n is abundant, and \
      0 otherwise. The mean of n is 100,000: n has probability (1/100001) * \
      (100000/100001)^n."
    problemConst := "BetterBound.Problems.AbundantNumber.problem"
    module := "BetterBound.Problems.AbundantNumber"
    b0num := 200002200015
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "12"
    sampleAnswer := "1" },
  { id := "sum-of-three-squares"
    title := "Is this number a sum of three squares?"
    summary := "The program takes a whole number n, 0 or more, and returns 1 if n = a * \
      a + b * b + c * c for some whole numbers a, b and c, and 0 otherwise. Zero is \
      allowed, so 5 = 4 + 1 + 0 counts. The mean of n is 1,000,000,000: n has \
      probability (1/1000000001) * (1000000000/1000000001)^n."
    problemConst := "BetterBound.Problems.SumOfThreeSquares.problem"
    module := "BetterBound.Problems.SumOfThreeSquares"
    b0num := 88000000158000000080
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "14"
    sampleAnswer := "1" },
  { id := "twin-primes-between-squares"
    title := "Are there twin primes between these squares?"
    summary := "Two prime numbers are twins if one is 2 more than the other, such as 11 \
      and 13. The program takes a whole number n, 0 or more, and returns 1 if there are \
      primes p and p + 2 with n * n < p and p + 2 < (n + 1) * (n + 1), and 0 otherwise. \
      Nobody knows whether the answer is 1 for every n above 122. The mean of n is \
      1,000,000,000: n has probability (1/1000000001) * (1000000000/1000000001)^n."
    problemConst := "BetterBound.Problems.TwinPrimes.problem"
    module := "BetterBound.Problems.TwinPrimes"
    b0num := 336000001428000002268000001609000000453
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "3"
    sampleAnswer := "1" },
  { id := "three-in-a-row"
    title := "Are there three in a row?"
    summary := "A board has 3 by 3 squares, and a player has put a stone on some of \
      them. The program takes a vector of 9 bits, the squares row by row, 1 for a stone \
      and 0 for none. It returns 1 if three stones stand in a line, across, down or \
      diagonally, and 0 otherwise. All 512 boards are equally likely."
    problemConst := "BetterBound.Problems.ThreeInARow.problem"
    module := "BetterBound.Problems.ThreeInARow"
    b0num := 65
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 512
    sampleInput := "(vector 1 0 0  0 1 0  0 0 1)"
    sampleAnswer := "1" },
  { id := "repair-bit"
    title := "What was the message before one bit flipped?"
    summary := "A message of 4 bits is sent as 7 bits, in places numbered 1 to 7. The \
      message is in places 3, 5, 6 and 7. The bits in places 1, 2 and 4 are chosen so \
      that the number of 1s is even in places 1, 3, 5, 7, in places 2, 3, 6, 7, and in \
      places 4, 5, 6, 7. On the way at most one of the 7 bits flips. The program takes a \
      vector of the 7 bits that arrive and returns a vector, which may be the input \
      vector itself, of the 7 bits that were sent. This is the Hamming code from 1950. \
      All 16 messages and all 8 cases, one of the 7 bits flipped or none, are equally \
      likely."
    problemConst := "BetterBound.Problems.RepairBit.problem"
    module := "BetterBound.Problems.RepairBit"
    b0num := 1273
    b0den := 16
    sizeCap := 10240
    budget := 2000000
    inputsRun := 128
    sampleInput := "(vector 1 1 1 0 0 1 0)"
    sampleAnswer := "#(1 1 1 0 0 0 0)" },
  { id := "three-friends"
    title := "Do three people all know each other?"
    summary := "The program is given who knows whom among v people. It takes a vector \
      of bits: v 1s, then a 0, then a table of v rows with v bits each, where the bit in \
      row a, column b is 1 if persons a and b know each other. The table reads the same \
      with rows and columns exchanged, and nobody counts as knowing themselves. The \
      program returns 1 if some three people all know each other, and 0 otherwise. The \
      mean of v is 16: v has probability (1/17) * (16/17)^v. Any two people know each \
      other with probability 1/8, independently of all others."
    problemConst := "BetterBound.Problems.ThreeFriends.problem"
    module := "BetterBound.Problems.ThreeFriends"
    b0num := 329144
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 1 0  0 1 1  1 0 1  1 1 0)"
    sampleAnswer := "1" },
  { id := "greatest-common-divisor"
    title := "What is the largest number that divides both?"
    summary := "The program takes two whole numbers from 0 to 65,535 and returns the \
      largest whole number that divides both. If one of them is 0, that is the other \
      one. The input is a vector of 32 bits: the first number, then the second, 16 bits \
      each with the least significant bit first. All pairs of numbers are equally \
      likely."
    problemConst := "BetterBound.Problems.GreatestCommonDivisor.problem"
    module := "BetterBound.Problems.GreatestCommonDivisor"
    b0num := 1114495
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 0)"
    sampleAnswer := "6" },
  { id := "largest-number"
    title := "What is the largest number in a list?"
    summary := "The program takes a vector holding a list of whole numbers from 0 to \
      255, one after another, 8 bits each with the least significant bit first. It \
      returns the largest one, or 0 for an empty list. Lists have 1,000 numbers on \
      average: the length is n with probability (1/1001) * (1000/1001)^n, and all of one \
      length are equally likely."
    problemConst := "BetterBound.Problems.LargestNumber.problem"
    module := "BetterBound.Problems.LargestNumber"
    b0num := 1098030
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0)"
    sampleAnswer := "3" },
  { id := "look-up"
    title := "Is this number in a sorted list?"
    summary := "The program takes a number and a list of numbers that is already in \
      order, smallest first, and returns 1 if the number is in the list, and 0 \
      otherwise. All numbers are from 0 to 1,023. The input is a vector of bits: the \
      number to look for, then the numbers of the list, 10 bits each with the least \
      significant bit first. Lists have 1,000 numbers on average: the length is n with \
      probability (1/1001) * (1000/1001)^n. The number to look for and the numbers of \
      the list are drawn from 0 to 1,023, all equally likely, and then the list is put \
      in order."
    problemConst := "BetterBound.Problems.LookUp.problem"
    module := "BetterBound.Problems.LookUp"
    b0num := 87125
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 0 1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 1 0 1 0 0 0 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "repeated-number"
    title := "Is some number in the list twice?"
    summary := "The program takes a vector holding a list of whole numbers from 0 to \
      65,535, one after another, 16 bits each with the least significant bit first. It \
      returns 1 if some number is in the list more than once, and 0 otherwise. Lists \
      have 100 numbers on average: the length is n with probability (1/101) * \
      (100/101)^n, and all of one length are equally likely."
    problemConst := "BetterBound.Problems.RepeatedNumber.problem"
    module := "BetterBound.Problems.RepeatedNumber"
    b0num := 1517563
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "repeated-number-in-place"
    title := "Find a repeated number without a second list"
    summary := "The program takes a vector holding a list of whole numbers from 0 to \
      65,535, one after another, 16 bits each with the least significant bit first. It \
      returns 1 if some number is in the list more than once, and 0 otherwise. The \
      program may not make any vector, so it may not use make-vector or number->vector. \
      It may change the input vector. Lists have 100 numbers on average: the length is n \
      with probability (1/101) * (100/101)^n, and all of one length are equally likely."
    problemConst := "BetterBound.Problems.RepeatedNumberInPlace.problem"
    module := "BetterBound.Problems.RepeatedNumberInPlace"
    b0num := 1517563
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "count-inversions"
    title := "How far is a list from being in order?"
    summary := "The program takes a vector holding a list of whole numbers from 0 to \
      255, one after another, 8 bits each with the least significant bit first. It \
      returns the number of pairs of places in the list where the earlier number is \
      larger than the later one. Lists have 1,000 numbers on average: the length is n \
      with probability (1/1001) * (1000/1001)^n, and all of one length are equally \
      likely."
    problemConst := "BetterBound.Problems.CountInversions.problem"
    module := "BetterBound.Problems.CountInversions"
    b0num := 1098549035
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "goldbach"
    title := "Is every even number up to m a sum of two primes?"
    summary := "The program takes a whole number m, 0 or more, and returns 1 if every \
      even number from 4 to m is the sum of two primes, and 0 if one is not. \
      Numbers have mean a million million: m has probability (1/(10^12 + 1)) * \
      (10^12/(10^12 + 1))^m. Goldbach's conjecture says that the answer is \
      always 1, but nobody has proved it."
    problemConst := "BetterBound.Problems.Goldbach.problem"
    module := "BetterBound.Problems.Goldbach"
    b0num := 288000000001236000000002020000000001494000000000448
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "20"
    sampleAnswer := "1" },
  { id := "sort-four"
    title := "Sort four numbers from 0 to 3"
    summary := "The program takes a vector of 8 bits holding four numbers from 0 to 3, \
      two bits each with the lower bit first, and returns a vector of 8 bits \
      holding the same four numbers from the smallest to the largest, in the \
      same form. All 256 inputs are equally likely."
    problemConst := "BetterBound.Problems.SortFour.problem"
    module := "BetterBound.Problems.SortFour"
    b0num := 8855
    b0den := 64
    sizeCap := 10240
    budget := 2000000
    inputsRun := 256
    sampleInput := "(vector 1 1 0 1 1 0 0 0)"
    sampleAnswer := "#(0 0 1 0 0 1 1 1)" },
  { id := "sort-bits"
    title := "Put a row of 0s and 1s in order"
    summary := "The program takes a vector of bits and returns a vector holding the same \
      bits in order: all the 0s, then all the 1s. It may return the input \
      vector itself. Rows have 1,000 bits on average: the length is n with \
      probability (1/1001) * (1000/1001)^n, and every row of that length is \
      equally likely."
    problemConst := "BetterBound.Problems.SortBits.problem"
    module := "BetterBound.Problems.SortBits"
    b0num := 10006009
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 0 1 0 0)"
    sampleAnswer := "#(0 0 0 1 1)" },
  { id := "divisible-by-three"
    title := "Is a number divisible by 3?"
    summary := "The program takes a whole number n, 0 or more, and returns 1 if 3 \
      divides n, and 0 if it does not. Numbers have mean 1,000: n has \
      probability (1/1001) * (1000/1001)^n."
    problemConst := "BetterBound.Problems.DivisibleByThree.problem"
    module := "BetterBound.Problems.DivisibleByThree"
    b0num := 7033
    b0den := 3
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "12"
    sampleAnswer := "1" },
  { id := "multiply"
    title := "Multiply two numbers"
    summary := "The program takes a vector holding two whole numbers a and b with the \
      same number w of binary digits: a's digits, then b's digits, each least \
      significant first. It returns the number a * b. The number of digits is \
      w with probability (1/101) * (100/101)^w, so 100 digits on average, and \
      all pairs of numbers with w digits are equally likely."
    problemConst := "BetterBound.Problems.Multiply.problem"
    module := "BetterBound.Problems.Multiply"
    b0num := 424520
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 1 1 1 0 1)"
    sampleAnswer := "30" },
  { id := "prime"
    title := "Is this number prime?"
    summary := "The program takes a whole number n, 0 or more, and returns 1 if n is \
      prime, and 0 if it is not. Numbers have mean 1,000,000: n has \
      probability (1/1000001) * (1000000/1000001)^n. The program may be at \
      most 1,024 bytes."
    problemConst := "BetterBound.Problems.Prime.problem"
    module := "BetterBound.Problems.Prime"
    b0num := 12000024000026
    b0den := 1
    sizeCap := 1024
    budget := 2000000
    inputsRun := 0
    sampleInput := "97"
    sampleAnswer := "1" },
  { id := "find-word"
    title := "Does a word appear in a text?"
    summary := "The program takes a vector holding a word of 16 bits, then a text of \
      bits, and returns 1 if the word appears in the text as 16 bits in a row, \
      and 0 if it does not. Texts have 1,000 bits on average: the length is n \
      with probability (1/1001) * (1000/1001)^n, and all words and texts of \
      that length are equally likely."
    problemConst := "BetterBound.Problems.FindWord.problem"
    module := "BetterBound.Problems.FindWord"
    b0num := 170182
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1 1 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "reach"
    title := "Can you drive from the first town to the last?"
    summary := "The program takes a map of v towns with one-way roads: a vector of v 1s, \
      a 0, then a grid of v * v bits, row by row, where the bit in row i, \
      column j is 1 if there is a road from town i to town j. It returns 1 if \
      you can drive from town 0 to town v - 1, and 0 if you cannot. Maps have \
      16 towns on average: v - 1 has probability (1/16) * (15/16)^(v - 1). \
      Each road is there with probability 1/8, all independently."
    problemConst := "BetterBound.Problems.Reach.problem"
    module := "BetterBound.Problems.Reach"
    b0num := 199913
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 1 0 0 1 0 0 0 1 0 0 0)"
    sampleAnswer := "1" },
  { id := "erdos-straus"
    title := "Write 4/n as 1/a + 1/b + 1/c"
    summary := "The program takes a whole number n of at least 1 and returns whole \
      numbers a, b and c of at least 1 with 4/n = 1/a + 1/b + 1/c, as a \
      vector: some number w of 1s, a 0, then a, b and c, each with exactly w \
      binary digits, least significant first. If there are none, as for n = 1, \
      it returns an empty vector. Numbers have mean about 1,000: n - 1 has \
      probability (1/1001) * (1000/1001)^(n - 1)."
    problemConst := "BetterBound.Problems.ErdosStraus.problem"
    module := "BetterBound.Problems.ErdosStraus"
    b0num := 203061801215100695243736460
    b0den := 1
    sizeCap := 1024
    budget := 2000000
    inputsRun := 0
    sampleInput := "5"
    sampleAnswer := "#(1 1 1 1 1 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 0 1 0 1 0)" },
  { id := "grid-product"
    title := "Multiply two grids of 0s and 1s"
    summary := "The program takes two square grids of 0s and 1s of size k, as a vector \
      of k 1s, a 0, then the first grid and the second, each k * k bits row by \
      row. It returns their product, k * k bits row by row, where 1 + 1 = 0: \
      the cell in row i, column j is 1 when an odd number of positions l have \
      a 1 in row i, column l of the first grid and in row l, column j of the \
      second. Grids have size 16 on average: k has probability (1/17) * \
      (16/17)^k, and all pairs of grids of that size are equally likely."
    problemConst := "BetterBound.Problems.GridProduct.problem"
    module := "BetterBound.Problems.GridProduct"
    b0num := 8416134
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 0 1 1 0 1 1 0 1 1)"
    sampleAnswer := "#(0 1 1 1)" },
  { id := "edit-distance"
    title := "How different are two strands of DNA?"
    summary := "The program takes two strands in the letters A, C, G and T (numbers 0 to \
      3, two bits each, lower bit first), as a vector of as many 1s as the \
      first strand has letters, a 0, the first strand, then the second. It \
      returns the fewest single-letter changes that turn the first into the \
      second, where a change puts in, takes out or replaces one letter. The \
      first strand has 100 letters on average: its length is n with \
      probability (1/101) * (100/101)^n, and its letters are random. The \
      second is always the first with a few random changes: each letter is kept with \
      probability 13/16, and otherwise, with probability 1/16 each, replaced \
      by a random letter, taken out, or followed by a random letter put in. Two strands \
      that this cannot give, such as AC and TTTTT, never come up."
    problemConst := "BetterBound.Problems.EditDistance.problem"
    module := "BetterBound.Problems.EditDistance"
    b0num := 842447298
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 1 1 1 1 0 0 0 1 0 0 1 1 1 0 0 0 1 1 1)"
    sampleAnswer := "1" },
  { id := "three-sat"
    title := "Can these conditions all be true at once? (3-SAT)"
    summary := "The program takes conditions on 12 unknowns, each true or false. A \
      condition says that at least one of three statements holds, where a \
      statement says that an unknown is true or false: 5 bits, the unknown's \
      number in 4 bits with the lower bit first, then the value. The vector \
      holds the conditions one after another, 15 bits each. The program \
      returns 1 if some choice of the 12 unknowns makes every condition hold, \
      and 0 if none does. There are 51 conditions on average: m has \
      probability (1/52) * (51/52)^m, and all lists of m conditions are \
      equally likely."
    problemConst := "BetterBound.Problems.ThreeSat.problem"
    module := "BetterBound.Problems.ThreeSat"
    b0num := 22073383
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 0
    sampleInput := "(vector 0 0 0 0 1 1 0 0 0 1 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0)"
    sampleAnswer := "1" },
  { id := "count-ones"
    title := "How many of 8 bits are 1?"
    summary := "The program takes a vector of 8 bits and returns how many of them are 1, a \
      number from 0 to 8. All 256 vectors are equally likely."
    problemConst := "BetterBound.Problems.CountOnes.problem"
    module := "BetterBound.Problems.CountOnes"
    b0num := 56
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 256
    sampleInput := "(vector 1 0 1 1 0 0 0 0)"
    sampleAnswer := "3" },
  { id := "add-two"
    title := "Add two small numbers"
    summary := "The program takes a vector of 8 bits that holds two numbers from 0 to 15, \
      four bits each, the lowest bit first. It returns their sum as a number. \
      All 256 pairs are equally likely."
    problemConst := "BetterBound.Problems.AddTwo.problem"
    module := "BetterBound.Problems.AddTwo"
    b0num := 48
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 256
    sampleInput := "(vector 0 1 0 1 1 1 0 0)"
    sampleAnswer := "13" },
  { id := "leap-year"
    title := "Is it a leap year?"
    summary := "The program takes a year from 1 to 400 and returns 1 if it is a leap year, \
      and 0 if not. A leap year can be divided by 4; a year that can be divided \
      by 100 is one only if it can also be divided by 400. After 400 years the \
      calendar repeats, so these years stand for all. All 400 are equally \
      likely."
    problemConst := "BetterBound.Problems.LeapYear.problem"
    module := "BetterBound.Problems.LeapYear"
    b0num := 469
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    inputsRun := 400
    sampleInput := "28"
    sampleAnswer := "1" },
  { id := "middle-of-three"
    title := "Which of three numbers is in the middle?"
    summary := "The program takes a vector of 9 bits that holds three numbers from 0 to 7, \
      three bits each, the lowest bit first. It returns the middle one as a \
      number: the one that is second when the three are put in order. All 512 \
      inputs are equally likely."
    problemConst := "BetterBound.Problems.MiddleOfThree.problem"
    module := "BetterBound.Problems.MiddleOfThree"
    b0num := 6517
    b0den := 64
    sizeCap := 10240
    budget := 2000000
    inputsRun := 512
    sampleInput := "(vector 0 1 1 1 0 0 0 0 1)"
    sampleAnswer := "4" }]

/-- Look up a problem by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
