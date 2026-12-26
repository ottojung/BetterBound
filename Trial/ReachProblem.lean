import Trial.Problem
import Trial.Reach

/-! # Problem `reach`: can you drive from the first town to the last? -/

open scoped ENNReal

namespace Steps.Reach

/-- A map of n + 1 towns: a number from 0 to 7 for each pair of towns. -/
abbrev Map (n : ℕ) := List.Vector (Fin 8) ((n + 1) * (n + 1))

/-- There is a road where the number is 0, so for one pair in eight. -/
def roadsOf {n : ℕ} (m : Map n) : Roads :=
  ((List.finRange ((n + 1) * (n + 1))).filter fun k => m.get k = 0).map
    fun k => (k.val / (n + 1), k.val % (n + 1))

noncomputable def problem : Problem where
  Input := Σ n, Map n
  args x := [.int ((x.1 + 1 : ℕ) : ℤ), roadsData (roadsOf x.2)]
  Correct x d := ∃ b, d = .bool b ∧ (b = true ↔ Drive (roadsOf x.2) 0 x.1)
  dist := BetterBound.Sized.geomUniform Map 15

theorem roads_in {n : ℕ} (m : Map n) : ∀ r ∈ roadsOf m, r.1 < n + 1 ∧ r.2 < n + 1 := by
  intro r hr
  simp only [roadsOf, List.mem_map] at hr
  obtain ⟨k, -, rfl⟩ := hr
  exact ⟨Nat.div_lt_of_lt_mul k.isLt, Nat.mod_lt _ (by omega)⟩

theorem roads_length {n : ℕ} (m : Map n) : (roadsOf m).length ≤ (n + 1) * (n + 1) := by
  rw [roadsOf, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem reference_certified :
    Certified problem reference (BetterBound.Lists.polyMean 15 [23, 22, 0, 30]) 1 := by
  refine problem.certify reference
    (fun x => (BetterBound.Lists.polyAt [23, 22, 0, 30] (x.1 + 1) : ℝ≥0∞)) _ _
    (by decide +kernel) (by decide +kernel) (fun x => ?_) ?_
  · refine (spec (x.1 + 1) (roadsOf x.2) (by omega) (roads_in x.2)).mono fun d n ⟨h1, h2⟩ => ⟨h1, ?_⟩
    have hl := Nat.mul_le_mul_left (x.1 + 1) (roads_length x.2)
    have : n ≤ BetterBound.Lists.polyAt [23, 22, 0, 30] (x.1 + 1) := by
      refine h2.trans ?_
      simp only [BetterBound.Lists.polyAt, List.length_cons, List.length_nil, List.sum_range_succ,
        List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      norm_num
      nlinarith
    exact_mod_cast this
  · rw [Nat.cast_one, div_one]
    exact BetterBound.Sized.expect_poly_succ_le Map 15 _ _ fun _ => le_rfl

#print axioms reference_certified
end Steps.Reach
