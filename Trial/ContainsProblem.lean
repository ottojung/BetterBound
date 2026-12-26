import Trial.Problem
import Trial.Contains

/-! # Problem `contains-one`: is there a `#t` in the vector? -/

open scoped ENNReal

namespace Steps.Contains

noncomputable def problem : Problem where
  Input := List Bool
  args x := [.vec (x.map .bool)]
  Correct x d := d = .bool (x.contains true)
  dist := BetterBound.BitStrings.d1

/-- The scan takes at most 23 steps on average. -/
theorem reference_certified : Certified problem reference 23 1 := by
  refine problem.certify reference (fun x => (14 : ℕ) * (x : List Bool).length + (9 : ℕ)) _ _
    (by decide +kernel) (by decide +kernel) (fun x => ?_) ?_
  · change List Bool at x
    simp only [Program.Answers, problem, putAll, Data.put, putAll_bools]
    exact (spec x).mono fun v s ⟨h1, h2⟩ => ⟨.bool _, by simp only [Shows]; exact h1, rfl,
      by exact_mod_cast h2⟩
  · refine le_trans (BetterBound.BitStrings.expect_linear_le _ 14 9 fun _ => le_rfl) (le_of_eq ?_)
    norm_num

#print axioms reference_certified
end Steps.Contains
