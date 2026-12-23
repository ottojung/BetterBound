import BetterBound.Registry
import BetterBound.Problems.ContainsOne

/-!
# The registry agrees with the problems

For each problem, the facts the tools read from `BetterBound.Registry` match the
problem's Lean definition, and the reference program is certified at B₀.
-/

namespace BetterBoundTests.Registry

open BetterBound

/-- The registry entry for `contains-one`. -/
def containsOne : ProblemInfo := (findProblem? "contains-one").get (by decide)

-- The checker test (`scripts/test-checker.sh`) confirms that this name is the
-- constant submissions must use.
example : containsOne.problemConst = "BetterBound.Problems.ContainsOne.problem" := by decide
example : containsOne.module = "BetterBound.Problems.ContainsOne" := by decide
example : containsOne.sizeCap = Problems.ContainsOne.problem.sizeCap := rfl
example : Certified Problems.ContainsOne.problem Problems.ContainsOne.reference
    containsOne.b0num containsOne.b0den :=
  Problems.ContainsOne.reference_certified

end BetterBoundTests.Registry
