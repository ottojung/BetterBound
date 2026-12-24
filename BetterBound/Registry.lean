/-!
# The list of problems

Facts about each problem version that the checking and recording tools need,
kept in a file without Mathlib so that those tools stay small. The test library
checks that each entry agrees with the problem's Lean definition, so the two
cannot drift apart.
-/

namespace BetterBound

/-- What the tools need to know about one problem version. -/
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
  /-- The size cap P in bytes. -/
  sizeCap : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- Empty while the version takes submissions. A closed version keeps its
  ledger and its records, takes no more submissions, and says here why it closed
  and which version replaced it. -/
  closed : String := ""
  /-- An input written in R5RS, and what a program prints for it with `write`,
  for the comment at the top of a program's Scheme file. -/
  sampleInput : String := "(vector 0 1 0)"
  sampleAnswer : String := "1"

/-- Every problem version: the open ones first, then the closed ones. -/
def problems : List ProblemInfo := [
  { id := "contains-one-v3"
    title := "Does a bit string contain a 1?"
    summary := "The input is a bit string held in vector register 0. Halt with \
      register 0 holding 1 if some bit is 1, and 0 otherwise. A string of \
      length n has probability 1/2^(2n+1): its length is n with probability \
      1/2^(n+1), and all strings of one length are equally likely. This toy \
      problem exists to test the whole pipeline."
    problemConst := "BetterBound.Problems.ContainsOne.problem"
    module := "BetterBound.Problems.ContainsOne"
    b0num := 14
    b0den := 1
    sizeCap := 10240
    budget := 100000 },
  { id := "sort-bytes-v3"
    title := "Sort a short list of bytes"
    summary := "The input is a list of bytes, each 8 bits with the least \
      significant bit first, stored one after another in the vector that \
      register 0 refers to. Halt with register 0 referring to a vector that \
      holds the same bytes, from the smallest value to the largest. A list of \
      n bytes has probability 1/(2^(n+1) * 256^n): its length is n with \
      probability 1/2^(n+1), and every list of that length is equally likely."
    problemConst := "BetterBound.Problems.SortBytes.problem"
    module := "BetterBound.Problems.SortBytes"
    b0num := 659
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    sampleInput := "(vector 0 1 0 0 0 0 0 0  1 0 0 0 0 0 0 0)"
    sampleAnswer := "#(1 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0)" },
  { id := "contains-one-v2"
    title := "Does a bit string contain a 1? (second version)"
    summary := "The second version of contains-one-v3. Its programs were written \
      in an earlier Scheme-like language, with while loops and numbers that \
      stop at 0."
    problemConst := "BetterBound.Problems.ContainsOne.problem"
    module := "BetterBound.Problems.ContainsOne"
    b0num := 11
    b0den := 1
    sizeCap := 10240
    budget := 100000
    closed := "Closed on Dec 24, 2026, when programs became a subset of R5RS \
      Scheme and numbers became whole numbers that can be negative. Its records \
      stay as they were. New submissions go to contains-one-v3." },
  { id := "sort-bytes-v2"
    title := "Sort a short list of bytes (second version)"
    summary := "The second version of sort-bytes-v3. Its programs were written \
      in an earlier Scheme-like language, with while loops and numbers that \
      stop at 0."
    problemConst := "BetterBound.Problems.SortBytes.problem"
    module := "BetterBound.Problems.SortBytes"
    b0num := 648
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    closed := "Closed on Dec 24, 2026, when programs became a subset of R5RS \
      Scheme and numbers became whole numbers that can be negative. Its records \
      stay as they were. New submissions go to sort-bytes-v3." },
  { id := "contains-one"
    title := "Does a bit string contain a 1? (first version)"
    summary := "The first version of contains-one-v3. It also took programs \
      written as raw machine instructions."
    problemConst := "BetterBound.Problems.ContainsOne.problem"
    module := "BetterBound.Problems.ContainsOne"
    b0num := 11
    b0den := 1
    sizeCap := 10240
    budget := 100000
    closed := "Closed on Dec 23, 2026, when submissions became Scheme programs \
      only. Its records stay as they were. New submissions go to contains-one-v3." },
  { id := "sort-bytes"
    title := "Sort a short list of bytes (first version)"
    summary := "The first version of sort-bytes-v3. It also took programs \
      written as raw machine instructions."
    problemConst := "BetterBound.Problems.SortBytes.problem"
    module := "BetterBound.Problems.SortBytes"
    b0num := 648
    b0den := 1
    sizeCap := 10240
    budget := 2000000
    closed := "Closed on Dec 23, 2026, when submissions became Scheme programs \
      only. Its records stay as they were. New submissions go to sort-bytes-v3." }
]

/-- Look up a problem version by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
