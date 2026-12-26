import BetterBound.Entry
import BetterBound.Problems.LargestNumber.Reference

/-!
# Problem `largest-number`: what is the largest number of a list?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
* **Reference program:** looks at one number after another and remembers the largest
  (`LargestNumber/Reference.lean`).
-/

namespace BetterBound.Problems.LargestNumber

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := args (x.map Fin.val)
  Correct x := Correct (x.map Fin.val)
  dist := Lists.geomUniform (Fin 256) 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 256)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 256)) : ∀ a ∈ x.map Fin.val, a < 256 := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 9 =
    Lists.polyAt [9, 30] n + Lists.polyAt [1, 2] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The reference program takes at most 51,928 steps on average. -/
theorem reference_certified : Certified problem reference 51928 1 :=
  sizedBy.certify [9, 30] [1, 2] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "largest-number"
  title := "What is the largest number in a list?"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns the \
    largest one, or 0 if the vector is empty. Lists have 1,000 numbers on average: the length \
    is n with probability (1/1001) * (1000/1001)^n, and all lists of one length are equally \
    likely."
  budget := 2000000
  sample := [.nums [7, 200, 31]]

end BetterBound.Problems.LargestNumber
