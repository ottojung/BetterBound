import BetterBound.Entry
import BetterBound.Problems.SortBytes.Reference

/-!
# Problem `sort-bytes`: sort a list of bytes

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000
  on average, and all lists of one length are equally likely.
* **Reference program:** bubble sort (`SortBytes/Reference.lean`).
-/

namespace BetterBound.Problems.SortBytes

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 256) 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Sorts.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 256)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 256)) : Small (x.map Fin.val) := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * onePass n + 9 =
    Lists.polyAt [9, 18, 47] n + Lists.polyAt [0, 2, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, onePass, place, one_mul, add_zero]; ring

/-- The reference program takes at most 162,932,420 steps on average. -/
theorem reference_certified : Certified problem reference 162932420 1 :=
  sizedBy.certify [9, 18, 47] [0, 2, 3] 1 0 11 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bytes"
  title := "Sort a list of bytes"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns a \
    vector of the same numbers from the smallest to the largest, which may be the input \
    vector itself. Lists have 1,000 numbers on average: the length is n with probability \
    (1/1001) * (1000/1001)^n, and all lists of one length are equally likely."
  budget := 2000000
  sample := [.nums [200, 3, 77]]

end BetterBound.Problems.SortBytes
