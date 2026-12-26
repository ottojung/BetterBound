import Trial.Problem
import Trial.Contains

/-! # Problem `contains-one`: is there a `#t` in the vector? -/

open scoped ENNReal

namespace Steps.Contains

noncomputable def problem : Problem where
  Input := List Bool
  args x := [.vec (x.map .bool)]
  Correct x d := d = .bool (x.contains true)
  dist := BetterBound.Lists.geomUniform Bool 1

/-- The scan takes at most 26.5 steps on average. -/
theorem reference_certified : Certified problem reference 53 2 := by
  refine problem.certify reference
    (fun x => ((2 * (x : List Bool).length * x.length + 29 * x.length + 18 : ℕ) : ℝ≥0∞) / (2 : ℕ)) _ _
    (by decide +kernel) (by decide +kernel) (fun x => ?_) ?_
  · change List Bool at x
    simp only [Program.Answers, problem, putAll, Data.put, putAll_bools]
    refine (spec x).mono fun v s ⟨h1, h2⟩ => ⟨.bool _, by simp only [Shows]; exact h1, rfl,
      le_div_of (by norm_num) ?_⟩
    have l := log2_le_line 1 x.length
    simp only [round] at h2
    norm_num at l
    nlinarith [Nat.mul_le_mul_left x.length l]
  · rw [Problem.mean_div]
    gcongr
    refine le_trans (BetterBound.Lists.expect_quadratic_le Bool 1 _ 2 29 18
      fun _ => by push_cast; exact le_rfl) (le_of_eq ?_)
    norm_num

#print axioms reference_certified
end Steps.Contains
