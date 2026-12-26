import BetterBound.Entry
import BetterBound.Problems.RepeatedNumber.Reference

/-!
# Problem `repeated-number`: is some number in the list twice?

* **Distribution:** a list has n numbers with probability (1/101) · (100/101)^n, 100 on average,
  and all lists of one length are equally likely.
* **Reference program:** compares every number with every later one
  (`RepeatedNumber/Reference.lean`).
-/

namespace BetterBound.Problems.RepeatedNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 65536)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 65536) 100

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 65536)

theorem sizedBy : SizedBy problem size 100 := sizedBy_length 100

theorem small (x : List (Fin 65536)) : ∀ a ∈ x.map Fin.val, a < 65536 := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * pair n + n * extra n + 2 * n.log2 + 18 =
    Lists.logsAt [[18, 23, 35], [2, 6, 2]] n (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, pair, extra, one_mul, add_zero]; ring

/-- The reference program takes at most 520,100 steps on average. -/
theorem reference_certified : Certified problem reference 520100 1 :=
  sizedBy.certify_logs 2 [[18, 23, 35], [2, 6, 2]] 1 0 8 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repeated-number"
  title := "Is some number in the list twice?"
  summary := "The program takes a vector of whole numbers from 0 to 65,535. It returns #t if \
    some number is in the vector more than once, and #f otherwise. Lists have 100 numbers on \
    average: the length is n with probability (1/101) * (100/101)^n, and all lists of one \
    length are equally likely."
  budget := 2000000
  sample := [.nums [5, 9, 5]]

end BetterBound.Problems.RepeatedNumber
