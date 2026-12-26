import BetterBound.Entry
import BetterBound.Problems.SortBits.Reference

/-!
# Problem `sort-bits`: put a list of 0s and 1s in order

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
* **Reference program:** bubble sort (`SortBits/Reference.lean`).
-/

namespace BetterBound.Problems.SortBits

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 2)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 2) 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Sorts.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 2)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 2)) : Small (x.map Fin.val) := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * place n + 18 =
    Lists.polyAt [18, 0, 42] n + Lists.polyAt [0, 0, 4] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, place, one_mul, add_zero]; ring

/-- The reference program takes at most 87,917,980 steps on average. -/
theorem reference_certified : Certified problem reference 87917980 1 :=
  sizedBy.certify_times 2 [18, 0, 42] [0, 0, 4] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bits"
  title := "Put a list of 0s and 1s in order"
  summary := "The program takes a vector of the numbers 0 and 1. It returns a vector of the \
    same numbers in order, all the 0s and then all the 1s, which may be the input vector \
    itself. Lists have 1,000 numbers on average: the length is n with probability (1/1001) * \
    (1000/1001)^n, and all lists of one length are equally likely."
  budget := 2000000
  sample := [.nums [1, 0, 1]]

end BetterBound.Problems.SortBits
