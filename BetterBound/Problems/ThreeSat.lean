import BetterBound.Entry
import BetterBound.Problems.ThreeSat.Reference

/-!
# Problem `three-sat`: can these conditions all be true at once?

* **Distribution:** there are 51 conditions on average, about 4.26 for each unknown, where
  random puzzles are hardest to settle. The number of conditions is m with probability
  (1/52) · (51/52)^m, and all lists of m conditions are equally likely.
* **Reference program:** tries all 4,096 choices (`ThreeSat/Reference.lean`). A choice meets a
  random condition with probability 7/8, so the program looks at 8 conditions or fewer for
  each choice on average, however many there are.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeSat

/-- An unknown, and whether the statement says that it is true. -/
abbrev Statement := Fin 12 × Bool

/-- The number that stands for a statement. -/
def number (s : Statement) : ℤ := if s.2 then s.1 + 1 else -(s.1 + 1)

abbrev Three := Statement × Statement × Statement

def condition (c : Three) : Condition := (number c.1, number c.2.1, number c.2.2)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Three
  args x := args (x.map condition)
  Correct x := Correct (x.map condition)
  dist := Lists.geomUniform Three 51

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

theorem valid_number (s : Statement) : Valid (number s) := by
  have := s.1.isLt
  unfold Valid number; split <;> omega

theorem allValid (x : List Three) : AllValid (x.map condition) := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨valid_number _, valid_number _, valid_number _⟩

/-! ## The average -/

/-- 1 if the statement does not hold for the choice `l`. -/
def fails (l : List Bool) (s : Statement) : ℕ := if holds l (number s) then 0 else 1

/-- Half of the 24 statements hold, whatever the choice is. -/
theorem sum_fails (l : List Bool) : ∑ s, fails l s = 12 := by
  have h (v : Fin 12) (b : Bool) : holds l (number (v, b)) = (l.getD v false == b) := by
    have h1 : (number (v, b)).natAbs - 1 = v := by unfold number; split <;> simp <;> omega
    have h2 : decide (0 < number (v, b)) = b := by cases b <;> simp [number]
    rw [holds, h1, h2]
  have h1 (v : Fin 12) : ∑ b, fails l (v, b) = 1 := by
    simp only [fails, h, Fintype.sum_bool]; cases l.getD v false <;> rfl
  rw [Fintype.sum_prod_type]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- What a choice costs on average, at most. -/
def average (d : ℕ) : ℕ := 8 * (54 + 2 * d)

theorem sum_perCondition (d : ℕ) (l : List Bool) :
    ∑ c : Three, (perCondition d l (condition c) + if met l (condition c) then average d else 0) ≤
      Fintype.card Three * average d := by
  have h (c : Three) : (perCondition d l (condition c) +
      if met l (condition c) then average d else 0) +
        fails l c.1 * (fails l c.2.1 * (fails l c.2.2 * average d)) =
      39 + 2 * d + 20 * fails l c.1 + 20 * (fails l c.1 * fails l c.2.1) + average d := by
    simp only [perCondition, looks, met, condition, fails]
    by_cases h1 : holds l (number c.1) <;> by_cases h2 : holds l (number c.2.1) <;>
      by_cases h3 : holds l (number c.2.2) <;> simp [h1, h2, h3] <;> omega
  have h1 := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => h c
  rw [Finset.sum_add_distrib] at h1
  simp only [Fintype.sum_prod_type (α₁ := Statement), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    smul_eq_mul, sum_fails] at h1 ⊢
  unfold average at h1 ⊢
  omega

/-- What the program costs on m conditions on average, at most. -/
theorem sum_total (n : ℕ) : ∑ v : List.Vector Three n,
    (total (v.toList.map condition).length.log2 (v.toList.map condition) 4096 4096 + 18) ≤
      Fintype.card Three ^ n * (4096 * (average n.log2 + (59 + n.log2)) + 18) := by
  have h (ks : List ℕ) : ∑ v : List.Vector Three n,
      (ks.map fun k => perChoice n.log2 (toBits k) (v.toList.map condition) + (59 + n.log2)).sum ≤
        Fintype.card Three ^ n * (ks.length * (average n.log2 + (59 + n.log2))) := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have h1 := Lists.sum_while_le Three (fun x => perChoice n.log2 (toBits k) (x.map condition))
        (fun c => perCondition n.log2 (toBits k) (condition c))
        (fun c => met (toBits k) (condition c)) (average n.log2) (Nat.zero_le _) (fun c x => le_rfl) (sum_perCondition _ _) n
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_vector, smul_eq_mul, List.length_cons] at h1 ih ⊢
      calc _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right h1 _) ih
        _ = _ := by ring
  simp only [List.length_map, List.Vector.toList_length, total, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card_vector, smul_eq_mul]
  rw [Nat.mul_add]
  simpa only [List.length_range', Finset.sum_add_distrib] using
    Nat.add_le_add_right (h (List.range' 4096 4096)) _

/-- That, as a number and a multiple of the logarithm. -/
theorem bound (n : ℕ) : 4096 * (average n.log2 + (59 + n.log2)) + 18 =
    Lists.polyAt [2011154] n + Lists.polyAt [69632] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, average, one_mul, add_zero]; ring

/-- The reference program takes at most 2,400,658 steps on average. -/
theorem reference_certified : Certified problem reference 2400658 1 :=
  problem.certify reference _ _ _ (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (allValid x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, Nat.cast_le.mpr h2⟩)
    (calc _ ≤ _ := Lists.expect_le_of_sum_le Three 51 _ _ sum_total
      _ ≤ _ := by
        simp only [bound]
        exact Lists.expect_log_le 51 [2011154] [69632] 1 0 5 (by decide +kernel))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-sat"
  title := "Can these conditions all be true at once? (3-SAT)"
  summary := "There are 12 unknowns, numbered 1 to 12, each true or false. The program takes a \
    vector of conditions. Each condition is a vector of three whole numbers from -12 to 12, \
    without 0: 7 says that unknown 7 is true, and -7 says that it is false. A condition is \
    met if at least one of its three statements holds. The program returns #t if some choice \
    of the 12 unknowns meets every condition, and #f otherwise. The number of \
    conditions is m with probability (1/52) * (51/52)^m, which is 51 on average, and each of \
    the three statements is any of the 24, all equally likely."
  budget := 2000000
  sample := [.vec [.ints [3, -7, 12], .ints [-3, -3, 5]]]

end BetterBound.Problems.ThreeSat
