import BetterBound.Registry
import BetterBound.Problems.ContainsOne
import BetterBound.Problems.SortBytes
import BetterBound.Problems.SortBytesLowMemory
import BetterBound.Problems.Collatz

/-!
# The registry agrees with the problems

For each problem, the facts the tools read from `BetterBound.Registry` match the
problem's Lean definition, and where a problem has a reference program, it is
certified at B₀.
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

/-- The registry entry for `collatz`, which declares B₀ and has no reference
program. -/
def collatz : ProblemInfo := (findProblem? "collatz").get (by decide +kernel)

example : collatz.problemConst = "BetterBound.Problems.Collatz.problem" := by decide
example : collatz.module = "BetterBound.Problems.Collatz" := by decide
example : collatz.sizeCap = Problems.Collatz.problem.sizeCap := rfl

-- These are all the problems, and the ones whose B₀ comes from a reference program.
example : problems.map (·.id) = ["contains-one", "sort-bytes",
  "sort-bytes-low-memory", "collatz"] := by decide +kernel
example : (problems.filter (·.reference)).map (·.id) =
    ["contains-one", "sort-bytes", "sort-bytes-low-memory"] := by
  decide +kernel

end BetterBoundTests.Registry
