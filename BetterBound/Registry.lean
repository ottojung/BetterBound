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
  /-- The starting record B₀, as numerator and denominator. -/
  b0num : Nat
  b0den : Nat
  /-- Whether B₀ is the certified score of a reference program. If not, the
  problem declares B₀ because no program is known to be provably correct. -/
  reference : Bool
  /-- The size cap P in bytes. -/
  sizeCap : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- An input written in R5RS, and what a program prints for it with `write`,
  for the comment at the top of a program's Scheme file. -/
  sampleInput : String
  sampleAnswer : String
  /-- Whether an accepted result waits for a person to look at it before it
  counts and the site announces it. A problem sets this when a result would be
  news far beyond the board, such as one that settles an open question
  (`$id-2122960737500393`). -/
  holdForReview : Bool := false

/-- Every problem. -/
def problems : List ProblemInfo := [
  { id := "contains-one"
    title := "Does a bit string contain a 1?"
    summary := "The program takes a vector of bits and returns 1 if some bit is \
      1, and 0 otherwise. A vector of length n has probability 1/2^(2n+1): its \
      length is n with probability 1/2^(n+1), and all vectors of one length \
      are equally likely. This toy problem exists to test the whole pipeline."
    problemConst := "BetterBound.Problems.ContainsOne.problem"
    module := "BetterBound.Problems.ContainsOne"
    b0num := 13
    b0den := 1
    reference := true
    sizeCap := 10240
    budget := 100000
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
    reference := true
    sizeCap := 10240
    budget := 2000000
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "sort-bytes-low-memory"
    title := "Sort a list of bytes with little extra memory"
    summary := "The program takes a vector holding a list of bytes, one after \
      another, each 8 bits with the least significant bit first. It returns a \
      vector, which may be the input vector itself, holding the same bytes \
      from the smallest value to the largest. Its extra memory may grow only as \
      fast as the number of digits in the list's length: the vectors it makes \
      and the numbers it holds count, and the input vector's own cells do not. \
      Lists have 1,000 bytes on average: the length is n with probability \
      (1/1001) * (1000/1001)^n, and every list of that length is equally likely."
    problemConst := "BetterBound.Problems.SortBytesLowMemory.problem"
    module := "BetterBound.Problems.SortBytesLowMemory"
    b0num := 310155014
    b0den := 1
    reference := true
    sizeCap := 10240
    budget := 2000000
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "collatz"
    title := "Does a number reach 1 in the Collatz sequence?"
    summary := "The program takes a whole number n of at least 1. Repeat: halve \
      n if it is even, otherwise replace it with 3n + 1. The program returns 1 \
      if this reaches 1, and 0 if it never does. The number n has probability \
      1/2^n. No program has been proved correct, because that would settle the \
      Collatz conjecture, so the problem sets its starting record at 68 steps, \
      about what the plain step-by-step program takes on average."
    problemConst := "BetterBound.Problems.Collatz.problem"
    module := "BetterBound.Problems.Collatz"
    b0num := 68
    b0den := 1
    reference := false
    sizeCap := 10240
    budget := 2000000
    sampleInput := "6"
    sampleAnswer := "1"
    holdForReview := true }
]

/-- Look up a problem by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
