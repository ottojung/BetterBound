import BetterBound.Entry
import BetterBound.Problems.ContainsOne.Reference

/-!
# Problem `contains-one`: does the vector contain `#t`?

* **Distribution:** a vector of length n has probability 1/2^(2n+1). Its length is n with
  probability 1/2^(n+1), 1 on average, and all vectors of one length are equally likely.
* **Reference program:** looks at one place after another (`ContainsOne/Reference.lean`).
-/

namespace BetterBound.Problems.ContainsOne

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args := args
  Correct := Correct
  dist := Lists.geomUniform Bool 1

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Bool)

theorem sizedBy : SizedBy problem size 1 := sizedBy_length 1

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 8 =
    Lists.polyAt [8, 16] n + Lists.polyAt [1, 2] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The reference program takes at most 27.5 steps on average. -/
theorem reference_certified : Certified problem reference 55 2 :=
  sizedBy.certify [8, 16] [1, 2] 1 0 1 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "contains-one"
  title := "Does a vector contain #t?"
  summary := "The program takes a vector of #t and #f. It returns #t if the vector \
    contains #t, and #f otherwise. A vector of length n has probability 1/2^(2n+1): its \
    length is n with probability 1/2^(n+1), and all vectors of one length are equally \
    likely."
  budget := 100000
  sample := [.bits [false, false, true, false]]

end BetterBound.Problems.ContainsOne
