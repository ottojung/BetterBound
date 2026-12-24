import BetterBound.Registry
import BetterBound.Problems.ContainsOne
import BetterBound.Problems.SortBytes

/-!
# The registry agrees with the problems

For each problem, the facts the tools read from `BetterBound.Registry` match the
problem's Lean definition, and the reference program is certified at B₀.
-/

namespace BetterBoundTests.Registry

open BetterBound

/-- The registry entry for `contains-one-v3`. -/
def containsOne : ProblemInfo := (findProblem? "contains-one-v3").get (by decide +kernel)

-- The checker test (`scripts/test-checker.sh`) confirms that this name is the
-- constant submissions must use.
example : containsOne.problemConst = "BetterBound.Problems.ContainsOne.problem" := by decide
example : containsOne.module = "BetterBound.Problems.ContainsOne" := by decide
example : containsOne.sizeCap = Problems.ContainsOne.problem.sizeCap := rfl
example : Certified Problems.ContainsOne.problem Problems.ContainsOne.reference
    containsOne.b0num containsOne.b0den :=
  Problems.ContainsOne.reference_certified

/-- The registry entry for `sort-bytes-v3`. -/
def sortBytes : ProblemInfo := (findProblem? "sort-bytes-v3").get (by decide +kernel)

example : sortBytes.problemConst = "BetterBound.Problems.SortBytes.problem" := by decide
example : sortBytes.module = "BetterBound.Problems.SortBytes" := by decide
example : sortBytes.sizeCap = Problems.SortBytes.problem.sizeCap := rfl
example : Certified Problems.SortBytes.problem Problems.SortBytes.reference
    sortBytes.b0num sortBytes.b0den :=
  Problems.SortBytes.reference_certified

-- The third versions are open and the earlier ones are closed.
example : ((findProblem? "contains-one-v3").map (·.closed.isEmpty)) = some true := by decide +kernel
example : ((findProblem? "sort-bytes-v3").map (·.closed.isEmpty)) = some true := by decide +kernel
example : ((findProblem? "contains-one-v2").map (·.closed.isEmpty)) = some false := by decide +kernel
example : ((findProblem? "sort-bytes-v2").map (·.closed.isEmpty)) = some false := by decide +kernel
example : ((findProblem? "contains-one").map (·.closed.isEmpty)) = some false := by decide +kernel
example : ((findProblem? "sort-bytes").map (·.closed.isEmpty)) = some false := by decide +kernel

end BetterBoundTests.Registry
