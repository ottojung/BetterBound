import BetterBound.Entry
import BetterBound.Problems.BalancedBrackets.Reference

/-!
# Problem `balanced-brackets`: does every bracket have its partner?

* **Distribution:** rows have 1,000 brackets on average: the length is n with probability
  (1/1001) · (1000/1001)^n, and all rows of one length are equally likely.
* **Reference program:** counts the open brackets along the whole row
  (`BalancedBrackets/Reference.lean`).
-/

namespace BetterBound.Problems.BalancedBrackets

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args := args
  Correct := Correct
  dist := Lists.geomUniform Bool 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Bool)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 12 =
    Lists.polyAt [12, 24] n + Lists.polyAt [1, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The reference program takes at most 56,885 steps on average. -/
theorem reference_certified : Certified problem reference 56885 1 :=
  sizedBy.certify [12, 24] [1, 3] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "balanced-brackets"
  title := "Are the brackets balanced?"
  summary := "The program takes a vector that stands for a row of brackets, #t for ( and #f \
    for ). It returns #t if the row is balanced, so that every bracket has its partner, as in \
    (()()), and #f otherwise. The empty row is balanced. Rows have 1,000 brackets on \
    average: the length is n with probability (1/1001) * (1000/1001)^n, and all rows of one \
    length are equally likely."
  budget := 2000000
  sample := [.bits [true, true, false, true, false, false]]

end BetterBound.Problems.BalancedBrackets
