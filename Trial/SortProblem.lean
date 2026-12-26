import Trial.Problem
import Trial.Sort

/-!
# Problem `sort-bytes`

The program takes a vector of whole numbers from 0 to 255 and gives back a
vector of the same numbers from the smallest to the largest. A list has n
numbers with probability (1/1001) · (1000/1001)^n, 1,000 on average, and all
lists of one length are equally likely.
-/

open scoped ENNReal
open BetterBound (Lists.geomUniform Lists.expect_quadratic_le)

namespace Steps.Sort

/-- A list of numbers as a value. -/
def list (l : List ℕ) : Data := .vec (l.map fun n : ℕ => .int n)

noncomputable def problem : Problem where
  Input := List (Fin 256)
  args x := [list (x.map Fin.val)]
  Correct x d := ∃ l : List ℕ, d = list l ∧ l.Perm (x.map Fin.val) ∧ l.Pairwise (· ≤ ·)
  dist := BetterBound.Lists.geomUniform (Fin 256) 1000

/-- Bubble sort takes at most 88,064,009 steps on average. -/
theorem reference_certified : Certified problem reference 88064009 1 := by
  refine problem.certify reference
    (fun x => (44 : ℕ) * (x : List (Fin 256)).length * x.length + (20 : ℕ) * x.length + (9 : ℕ)) _ _
    (by decide +kernel) (by decide +kernel) (fun x => ?_) ?_
  · change List (Fin 256) at x
    have h := spec (x.map Fin.val)
    simp only [Program.Answers, problem, list, putAll, Data.put, putAll_nats]
    refine h.mono fun v s ⟨h1, h2, h3⟩ => ?_
    have hp := passes_sorted (x.map Fin.val)
    refine ⟨list _, ?_, ⟨_, rfl, hp.2, hp.1⟩, ?_⟩
    · rw [h1, h2]; simp only [list, Shows]
      exact ⟨_, _, rfl, rfl, showsAll_nats _ _⟩
    · rw [List.length_map] at h3
      calc (s.steps : ℝ≥0∞) ≤ ((44 * (x.length * x.length) + 20 * x.length + 9 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast h3
        _ = _ := by push_cast; ring
  · refine le_trans (BetterBound.Lists.expect_quadratic_le (Fin 256) 1000 _ 44 20 9
      fun _ => le_rfl) (le_of_eq ?_)
    norm_num

#print axioms reference_certified

end Steps.Sort
