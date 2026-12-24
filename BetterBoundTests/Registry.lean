import BetterBound.Registry
import BetterBound.Problems.ContainsOne
import BetterBound.Problems.SortBytes
import BetterBound.Problems.SortBytesLowMemory

/-!
# The registry agrees with the problems

For each problem, the facts the tools read from `BetterBound.Registry` match the
problem's Lean definition, and every problem's reference program is certified at
exactly the registry's B₀ (`$id-5198616055601012`). `proved` names the problems
checked here and must be all of them, so a new problem cannot be added without
its certificate.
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

/-- The problems whose reference program is certified at B₀ above. -/
def proved : List String := ["contains-one", "sort-bytes", "sort-bytes-low-memory"]

-- That is every problem.
example : problems.map (·.id) = proved := by decide +kernel

end BetterBoundTests.Registry
