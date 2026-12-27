import BetterBound.Problems.ThreeSat
import BetterBound.Certify
import BetterBound.Library.BinaryDigits

/-! # The starting program for `three-sat`

It tries all 4,096 choices of values for the 12 unknowns. For each choice it goes through
the conditions and stops at the first one that is not met.
-/

open scoped ENNReal
open BetterBound BetterBound.Problems BetterBound.Problems.ThreeSat

namespace Submission

def program : Program := scheme_file! "program.scm"

/-! ## Choices -/

/-- Whether a statement holds for a choice, in which place 0 is the value of unknown 1. -/
def holds (l : List Bool) (s : Int) : Bool := l.getD (s.natAbs - 1) false == decide (0 < s)

def met (l : List Bool) (c : Condition) : Bool := holds l c.1 || holds l c.2.1 || holds l c.2.2

/-- A statement about one of the 12 unknowns. -/
def Valid (s : Int) : Prop := 1 ≤ s.natAbs ∧ s.natAbs ≤ 12

/-- Every condition is about the 12 unknowns. -/
def AllValid (cs : List Condition) : Prop := ∀ c ∈ cs, Valid c.1 ∧ Valid c.2.1 ∧ Valid c.2.2

/-- The numbers from 4096 to 8191 give every choice. -/
theorem satisfiable_iff {cs : List Condition} (hc : AllValid cs) :
    Satisfiable cs ↔ ∃ k, 4096 ≤ k ∧ k < 8192 ∧ cs.all (met (toBits k)) = true := by
  constructor
  · rintro ⟨a, h⟩
    let l := (List.range 12).map fun v => a (v + 1)
    have hl : l.length = 12 := by simp [l]
    obtain ⟨hd, -⟩ := toBits_ofBits l
    have h1 := ofBits_lt (l ++ [true])
    have h2 : ¬ ofBits (l ++ [true]) < 2 ^ 12 := fun h => by
      have := length_toBits_le h; rw [hd] at this; simp [hl] at this
    have hs : ∀ s, Valid s → Holds a s → holds (l ++ [true]) s = true := fun s ⟨h3, h4⟩ h5 => by
      have : (l ++ [true]).getD (s.natAbs - 1) false = a s.natAbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        simp [l, show s.natAbs - 1 < 12 by omega, show s.natAbs - 1 + 1 = s.natAbs by omega]
      rw [holds, this, h5]; simp
    refine ⟨ofBits (l ++ [true]), by omega, by simpa [hl] using h1,
      List.all_eq_true.mpr fun c hm => ?_⟩
    obtain ⟨v1, v2, v3⟩ := hc c hm
    rw [hd]; simp only [met, Bool.or_eq_true]
    rcases h c hm with h | h | h
    · exact .inl (.inl (hs _ v1 h))
    · exact .inl (.inr (hs _ v2 h))
    · exact .inr (hs _ v3 h)
  · rintro ⟨k, -, -, h⟩
    refine ⟨fun v => (toBits k).getD (v - 1) false, fun c hm => ?_⟩
    simpa [met, holds, Met, Holds, or_assoc] using List.all_eq_true.mp h c hm

/-! ## What it costs -/

/-- How many statements of a condition the program looks at. -/
def looks (l : List Bool) (c : Condition) : Nat :=
  if holds l c.1 then 1 else if holds l c.2.1 then 2 else 3

/-- What looking at a condition costs. `d` is the logarithm of the number of conditions. -/
def perCondition (d : Nat) (l : List Bool) (c : Condition) : Nat := 19 + 2 * d + 20 * looks l c

/-- What going through the conditions costs, up to the first one that is not met. -/
def perChoice (d : Nat) (l : List Bool) : List Condition → Nat
  | [] => 0
  | c :: cs => perCondition d l c + if met l c then perChoice d l cs else 0

/-- What the numbers from `k` on cost if there are `n` left. -/
def total (d : Nat) (cs : List Condition) (k n : Nat) : Nat :=
  ((List.range' k n).map fun k => perChoice d (toBits k) cs + (59 + d)).sum

/-! ## The program does that -/

/-- In the heap `H`, vector `id` holds the conditions. -/
def Has (H : Heap) (id : Nat) (cs : List Condition) : Prop :=
  ∃ cells, H[id]? = some cells ∧ cells.length = cs.length ∧
    ∀ (k : Nat) (h : k < cs.length), ∃ i, cells[k]? = some (.vec i) ∧
      H[i]? = some [.int cs[k].1, .int cs[k].2.1, .int cs[k].2.2]

theorem Has.keep {H : Heap} {id : Nat} {cs : List Condition} (h : Has H id cs) (H' : Heap) :
    Has (H ++ H') id cs := by
  obtain ⟨cells, h1, h2, h3⟩ := h
  exact ⟨cells, BetterBound.keep h1 _, h2, fun k hk =>
    let ⟨i, h4, h5⟩ := h3 k hk; ⟨i, h4, BetterBound.keep h5 _⟩⟩

theorem has_of_shows {H : Heap} {v : Val} {cs} (h : Shows H v (conditionsData cs)) :
    ∃ id, v = .vec id ∧ Has H id cs := by
  simp only [conditionsData, Shows] at h
  obtain ⟨id, cells, h1, h2, h3⟩ := h
  refine ⟨id, h1, cells, h2, by simpa using h3.length, fun k hk => ?_⟩
  obtain ⟨v, h4, h5⟩ := h3.get (i := k)
    (d := .vec [.int cs[k].1, .int cs[k].2.1, .int cs[k].2.2]) (by simp [hk])
  simp only [Shows, ShowsAll] at h5
  obtain ⟨i, c, rfl, h6, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := h5
  exact ⟨i, h4, h6⟩

section
variable {H : Heap} {ch : Nat} {l : List Bool}
  (hl : H[ch]? = some (l.map .bool)) (h12 : 12 ≤ l.length)
include hl h12

theorem holds_spec (s : Int) (hs : Valid s) (t : Nat) :
    Calls program 0 [.int s, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool (holds l s) ∧ u.heap = H ∧ u.steps ≤ t + 14 := by
  obtain ⟨h1, h2⟩ := hs
  have hi : s.natAbs - 1 < l.length := by omega
  have hc : (l.map Val.bool)[s.natAbs - 1]? = some (.bool l[s.natAbs - 1]) := by simp [hi]
  have h3 : longest s 1 (s - 1) ≤ 3 := longest_le (by omega) (by omega) (by omega)
  have h4 : longest (-1) s (-1 - s) ≤ 3 := longest_le (by omega) (by omega) (by omega)
  enter
  split
  · next h =>
    refine ⟨by omega, _, hl, ?_⟩
    rw [show (s - 1).toNat = s.natAbs - 1 by omega, hc]
    step
    simp [holds, h, hi]; omega
  · next h =>
    refine ⟨by omega, _, hl, ?_⟩
    rw [show (-1 - s).toNat = s.natAbs - 1 by omega, hc]
    step
    split <;> next h5 => simp [holds, h, hi] at h5 ⊢; simp [h5]; omega

theorem met_spec {id : Nat} {c : Condition} (hc : H[id]? = some [.int c.1, .int c.2.1, .int c.2.2])
    (hv : Valid c.1 ∧ Valid c.2.1 ∧ Valid c.2.2) (t : Nat) :
    Calls program 1 [.vec id, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool (met l c) ∧ u.heap = H ∧ u.steps ≤ t + 20 * looks l c := by
  enter [hc]
  refine (holds_spec hl h12 _ hv.1 _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
  simp only at h1
  step
  split
  · next e1 =>
    step [hc]
    refine (holds_spec hl h12 _ hv.2.1 _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
    simp only at h2
    step
    split
    · next e2 =>
      step [hc]
      refine (holds_spec hl h12 _ hv.2.2 _).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, rfl, h3⟩
      simp only at h3
      simp [met, looks, e1, e2]; omega
    · next e2 => simp [met, looks, e1, e2]; omega
  · next e1 => simp [met, looks, e1]; omega

theorem all_met_spec {id : Nat} {cs : List Condition} (hH : Has H id cs) (hc : AllValid cs)
    (n i t : Nat) (hn : i + n = cs.length) :
    Calls program 2 [.vec id, .int i, .vec ch] ⟨H, t⟩ fun v u =>
      v = .bool ((cs.drop i).all (met l)) ∧ u.heap = H ∧
        u.steps ≤ t + perChoice cs.length.log2 l (cs.drop i) + cs.length.log2 + 7 := by
  obtain ⟨cells, h1, h2, h3⟩ := hH
  have he : shorter i cs.length ≤ cs.length.log2 := shorter_log (by omega)
  induction n generalizing i t with
  | zero =>
    enter [h1, h2]
    simp [show i = cs.length by omega, perChoice] at he ⊢; omega
  | succ n ih =>
    have hi : i < cs.length := by omega
    obtain ⟨j, h4, h5⟩ := h3 i hi
    have h6 : longest i 1 (i + 1 : Nat) ≤ cs.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    rw [List.drop_eq_getElem_cons hi, perChoice, List.all_cons]
    enter [h1, h2, h4]
    rw [ite_eq_right (by omega)]
    refine (met_spec hl h12 h5 (hc _ (List.getElem_mem hi)) _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h7⟩
    simp only at h7
    step
    split
    · next h8 =>
      simp [h8, perCondition]; omega
    · next h8 =>
      have h8 : met l cs[i] = true := by simpa using h8
      refine (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v u ⟨h9, h10, h11⟩ =>
        ⟨by rw [h9, h8, Bool.true_and], h10, ?_⟩
      simp only [perCondition, h8, ite_true]; omega
end

theorem try_spec {id : Nat} {cs : List Condition} (hc : AllValid cs) (n k t : Nat)
    (hn : k + n = 8192) (hk : 4096 ≤ k) (H : Heap) (hH : Has H id cs) :
    Calls program 3 [.vec id, .int k] ⟨H, t⟩ fun v u =>
      u.steps ≤ t + total cs.length.log2 cs k n + 17 ∧
        ∃ r, v = .bool r ∧
          (r = true ↔ ∃ j, k ≤ j ∧ j < 8192 ∧ cs.all (met (toBits j)) = true) := by
  induction n generalizing k t H with
  | zero =>
    have h1 : shorter k 8192 ≤ 13 := shorter_le (by omega)
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨by omega, by simp; omega⟩
  | succ n ih =>
    have h1 : shorter k 8192 ≤ 12 := shorter_le (by omega)
    have h2 : longest k 1 (k + 1 : Nat) ≤ 13 := longest_le (by omega) (by omega) (by omega)
    have h3 : (toBits k).length ≤ 13 := length_toBits_le (by omega)
    have h4 : 12 ≤ (toBits k).length := by
      have := ofBits_lt (toBits k); rw [ofBits_toBits] at this
      exact Nat.le_of_not_lt fun h => by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show (toBits k).length ≤ 11 by omega)
        omega
    have hr : total cs.length.log2 cs k (n + 1) = perChoice cs.length.log2 (toBits k) cs +
        (59 + cs.length.log2) + total cs.length.log2 cs (k + 1) n := by
      simp [total, List.range'_succ]
    enter
    rw [ite_eq_right (by omega)]
    refine (all_met_spec get_last h4 (hH.keep _) hc cs.length 0 _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    simp only [List.drop_zero] at h5 ⊢
    step
    split
    · next h6 =>
      refine (ih (k + 1) _ (by omega) (by omega) _ (hH.keep _)).mono
        fun v u ⟨h7, r, h8, h9⟩ => ⟨by omega, r, h8, h9.trans ?_⟩
      refine ⟨fun ⟨j, h10, h11⟩ => ⟨j, by omega, h11⟩, fun ⟨j, h10, h11, h12⟩ => ⟨j, ?_, h11, h12⟩⟩
      rcases Nat.eq_or_lt_of_le h10 with rfl | h
      · rw [h6] at h12; cases h12
      · exact h
    · next h6 =>
      have h6 : ∃ j, k ≤ j ∧ j < 8192 ∧ cs.all (met (toBits j)) = true :=
        ⟨k, Nat.le_refl k, by omega, by simpa using h6⟩
      exact ⟨by omega, by simpa using h6⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (cs : List Condition) (hc : AllValid cs) :
    program.Answers (args cs) fun d n =>
      Correct cs d ∧ n ≤ total cs.length.log2 cs 4096 4096 + 18 := by
  obtain ⟨-, hs⟩ := (conditionsData cs).put_spec []
  obtain ⟨id, h1, hH⟩ := has_of_shows hs
  simp only [Program.Answers, args, putAll, h1]
  generalize ((conditionsData cs).put []).2 = H at hH
  show Calls program 4 _ _ _
  enter
  exact (try_spec hc 4096 4096 _ rfl (Nat.le_refl _) H hH).mono fun v u ⟨h2, r, h3, h4⟩ =>
    ⟨.bool r, h3, Data.says_bool (h4.trans (satisfiable_iff hc).symm), by omega⟩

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

/-- The program takes at most 2,400,658 steps on average. -/
theorem certificate : Certified problem program 2400658 1 :=
  problem.certify program _ _ _ (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (allValid x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, Nat.cast_le.mpr h2⟩)
    (calc _ ≤ _ := Lists.expect_le_of_sum_le Three 51 _ _ sum_total
      _ ≤ _ := by
        simp only [bound]
        exact Lists.expect_log_le 51 [2011154] [69632] 1 0 5 (by decide +kernel))

end Submission
