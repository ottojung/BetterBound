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

open BetterBound.Lists in
/-- The logarithm in the bound is below a line. -/
theorem scaled (n t : ℕ) (h : t ≤ n * onePass n + 9) :
    2048 * t ≤ polyAt [18432, 77824, 157698, 3] n := by
  have hp : polyAt [18432, 77824, 157698, 3] n =
      18432 + (77824 * n + (157698 * n ^ 2 + 3 * n ^ 3)) := by
    simp [polyAt, List.range_succ]
  have l := Nat.mul_le_mul_left (n * (3 * n + 2)) (log2_le_line 11 n)
  rw [hp]
  simp only [onePass, place] at h
  generalize n.log2 = g at *
  norm_num at l
  zify at h l ⊢
  linarith

/-- Bubble sort, by the number of steps on average. -/
theorem reference_certified :
    Certified problem reference (BetterBound.Lists.polyMean 1000 [18432, 77824, 157698, 3]) 2048 := by
  refine problem.certify reference (fun x => ((BetterBound.Lists.polyAt [18432, 77824, 157698, 3]
      (x : List (Fin 256)).length : ℕ) : ℝ≥0∞) / (2048 : ℕ)) _ _
    (by decide +kernel) (by decide +kernel) (fun x => ?_) ?_
  · change List (Fin 256) at x
    have h := spec (x.map Fin.val) (by
      intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt)
    simp only [Program.Answers, problem, list, putAll, Data.put, putAll_nats]
    refine h.mono fun v s ⟨h1, h2, h3⟩ => ?_
    refine ⟨list _, ?_, ⟨_, rfl, passes_perm _ _, passes_sorted _ _ rfl⟩, le_div_of (by norm_num) ?_⟩
    · rw [h1, h2]; simp only [list, Shows]
      exact ⟨_, _, rfl, rfl, showsAll_nats _ _⟩
    · rw [List.length_map] at h3
      exact scaled _ _ h3
  · rw [Problem.mean_div]
    gcongr
    refine (le_of_eq (BetterBound.Lists.expect_length (Fin 256) 1000 fun n =>
      ((BetterBound.Lists.polyAt [18432, 77824, 157698, 3] n : ℕ) : ℝ≥0∞))).trans ?_
    exact BetterBound.Lists.expect_polyAt_le 1000 [18432, 77824, 157698, 3]

#print axioms reference_certified

end Steps.Sort
