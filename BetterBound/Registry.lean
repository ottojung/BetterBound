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

/-- Every problem. -/
def problems : List ProblemInfo := [
  { id := "contains-one"
    title := "Does a bit string contain a 1?"
    summary := "The input is a bit string held in vector register 0. Halt with \
      register 0 holding 1 if some bit is 1, and 0 otherwise. A string of \
      length n has probability 1/2^(2n+1): its length is n with probability \
      1/2^(n+1), and all strings of one length are equally likely. This toy \
      problem exists to test the whole pipeline."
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
    title := "Sort a short list of bytes"
    summary := "The input is a list of bytes, each 8 bits with the least \
      significant bit first, stored one after another in the vector that \
      register 0 refers to. Halt with register 0 referring to a vector that \
      holds the same bytes, from the smallest value to the largest. A list of \
      n bytes has probability 1/(2^(n+1) * 256^n): its length is n with \
      probability 1/2^(n+1), and every list of that length is equally likely."
    problemConst := "BetterBound.Problems.SortBytes.problem"
    module := "BetterBound.Problems.SortBytes"
    b0num := 579
    b0den := 1
    reference := true
    sizeCap := 10240
    budget := 2000000
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "collatz"
    title := "Does a number reach 1 in the Collatz sequence?"
    summary := "The input is a whole number n of at least 1, held in register 0. \
      Repeat: halve n if it is even, otherwise replace it with 3n + 1. Halt with \
      register 0 holding 1 if this reaches 1, and 0 if it never does. The number \
      n has probability 1/2^n. No program has been proved correct, because that \
      would settle the Collatz conjecture, so the problem sets its starting \
      record at 68 steps, about what the plain step-by-step program takes on \
      average."
    problemConst := "BetterBound.Problems.Collatz.problem"
    module := "BetterBound.Problems.Collatz"
    b0num := 68
    b0den := 1
    reference := false
    sizeCap := 10240
    budget := 2000000
    sampleInput := "6"
    sampleAnswer := "1" }
]

/-- Look up a problem by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
