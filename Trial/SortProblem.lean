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

/-- Bubble sort, by the number of steps on average. -/
theorem reference_certified :
    Certified problem reference (BetterBound.Lists.polyMean 1000 [18432, 86016, 159746, 3]) 2048 := by
  refine problem.certify reference (fun x => ((BetterBound.Lists.polyAt [18432, 86016, 159746, 3]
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
      have l := log2_le_line 11 x.length
      generalize x.length = n at *
      simp only [onePass, place] at h3
      rw [show BetterBound.Lists.polyAt [18432, 86016, 159746, 3] n =
        18432 + 86016 * n + 159746 * n ^ 2 + 3 * n ^ 3 by
          simp [BetterBound.Lists.polyAt, List.range_succ]]
      norm_num at l
      generalize n.log2 = g at *
      have h4 : n * (2048 * g) ≤ n * (20480 + n) := Nat.mul_le_mul_left n l
      have h5 : 2048 * (n * (48 + 3 * g) + 22 + 2 * g) ≤
          3 * (n * (20480 + n)) + 98304 * n + 45056 + 2 * (20480 + n) := by nlinarith
      nlinarith [Nat.mul_le_mul_left n h5]
  · rw [Problem.mean_div]
    gcongr
    exact (BetterBound.Lists.expect_length (Fin 256) 1000 _).trans_le
      (BetterBound.Lists.expect_polyAt_le 1000 _)

#print axioms reference_certified

end Steps.Sort
