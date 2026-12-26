import BetterBound.Entry
import BetterBound.Problems.CountInversions.Reference

/-!
# Problem `count-inversions`: how far is a list from being in order?

* **Distribution:** a list has n numbers with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
* **Reference program:** compares every number with every later one
  (`CountInversions/Reference.lean`).
-/

namespace BetterBound.Problems.CountInversions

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

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * pair n + n * extra n + 2 * n.log2 + 18 =
    Lists.polyAt [18, 29, 35] n + Lists.polyAt [2, 9, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, pair, extra, one_mul, add_zero]; ring

/-- The reference program takes at most 69,504,145 steps on average. -/
theorem reference_certified : Certified problem reference 69504145 1 :=
  sizedBy.certify_times 2 [18, 29, 35] [2, 9, 3] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "count-inversions"
  title := "How far is a list from being in order?"
  summary := "The program takes a vector of whole numbers from 0 to 255. It returns the number \
    of pairs of places where the earlier number is larger than the later one. Lists have 1,000 \
    numbers on average: the length is n with probability (1/1001) * (1000/1001)^n, and all \
    lists of one length are equally likely."
  budget := 2000000
  sample := [.nums [3, 1, 2]]

end BetterBound.Problems.CountInversions
