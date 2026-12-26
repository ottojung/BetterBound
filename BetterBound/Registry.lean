import BetterBound.ProblemInfo

/-! Written by `scripts/problem-facts.lean` from the problems' own files. Do not change it by hand. -/

namespace BetterBound

/-- Every problem. -/
def problems : List ProblemInfo := [
  { id := "contains-one"
    module := "BetterBound.Problems.ContainsOne"
    num := 55
    den := 2
    maxSize := 1000
    budget := 100000
    inputsRun := 0
    sample := [.vec [.bool false, .bool false, .bool true, .bool false]]
    sampleAnswer := .bool true },
  { id := "sort-bytes"
    module := "BetterBound.Problems.SortBytes"
    num := 162932420
    den := 1
    maxSize := 1000
    budget := 2000000
    inputsRun := 0
    sample := [.vec [.int 200, .int 3, .int 77]]
    sampleAnswer := .vec [.int 3, .int 77, .int 200] },
  { id := "sort-bytes-low-memory"
    module := "BetterBound.Problems.SortBytesLowMemory"
    num := 162932420
    den := 1
    maxSize := 1000
    budget := 2000000
    inputsRun := 0
    sample := [.vec [.int 200, .int 3, .int 77]]
    sampleAnswer := .vec [.int 3, .int 77, .int 200] },
  { id := "reach"
    module := "BetterBound.Problems.Reach"
    num := 1380064
    den := 1
    maxSize := 1000
    budget := 2000000
    inputsRun := 0
    sample := [.int 3, .vec [.vec [.int 0, .int 1], .vec [.int 1, .int 2]]]
    sampleAnswer := .bool true },
  { id := "count-ones"
    module := "BetterBound.Problems.CountOnes"
    num := 41009
    den := 256
    maxSize := 1000
    budget := 2000000
    inputsRun := 256
    sample := [.vec [.bool true, .bool false, .bool true, .bool true, .bool false, .bool false, .bool false, .bool false]]
    sampleAnswer := .int 3 }]

/-- Look up a problem by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
