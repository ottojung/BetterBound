import BetterBound.ProblemInfo

namespace BetterBound

def problems : List ProblemInfo := [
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
