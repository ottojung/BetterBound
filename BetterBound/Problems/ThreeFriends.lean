import BetterBound.Entry
import BetterBound.Problems.ThreeFriends.Reference

/-!
# Problem `three-friends`: are three people all friends with each other?

* **Distribution:** groups have 16 people on average: v people have probability
  (1/17) · (16/17)^v. Every two people are friends with probability 1/8, all independently.
* **Reference program:** marks the friends of each person, and looks for two of them who are
  friends (`ThreeFriends/Reference.lean`).
-/

namespace BetterBound.Problems.ThreeFriends

/-- A group of `v` people: a number from 0 to 7 for every two people, in both orders. Only the
one with the smaller person first is used. -/
abbrev Group (v : ℕ) := Fin v → Fin v → Fin 8

/-- Two different people, the smaller one first. -/
def twos (v : ℕ) : List (Fin v × Fin v) :=
  (List.finRange v ×ˢ List.finRange v).filter fun p => p.1 < p.2

/-- Two people are friends where the number is 0, so with probability 1/8. -/
def pairsOf {v : ℕ} (g : Group v) : Pairs :=
  ((twos v).filter fun p => g p.1 p.2 = 0).map fun p => (p.1.val, p.2.val)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ v, Group v
  args x := args x.1 (pairsOf x.2)
  Correct x := Correct (pairsOf x.2)
  dist := Sized.geomUniform Group 16

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

theorem pairs_in {v : ℕ} (g : Group v) : ∀ p ∈ pairsOf g, p.1 < v ∧ p.2 < v := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1.isLt, q.2.isLt⟩

/-! ## The average number of pairs -/

/-- One group in eight has a given pair of friends. -/
theorem card_friends {v : ℕ} (a b : Fin v) :
    8 * ∑ g : Group v, (if g a b = 0 then 1 else 0) = Fintype.card (Group v) := by
  have h : ∀ j : Fin 8, ∑ g : Group v, (if g a b = j then 1 else 0) =
      ∑ g : Group v, (if g a b = 0 then 1 else 0) := fun j =>
    Fintype.sum_equiv (Equiv.subRight (Pi.single a (Pi.single b j))) _ _ fun g => by
      simp [sub_eq_zero]
  calc _ = ∑ j : Fin 8, ∑ g : Group v, (if g a b = j then 1 else 0) := by simp [h]
    _ = ∑ g : Group v, ∑ j : Fin 8, (if g a b = j then 1 else 0) := Finset.sum_comm
    _ = _ := by simp

theorem sum_friends {v : ℕ} (l : List (Fin v × Fin v)) :
    8 * ∑ g : Group v, (l.filter fun p => g p.1 p.2 = 0).length =
      Fintype.card (Group v) * l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have : ∀ g : Group v, ((p :: l).filter fun p => g p.1 p.2 = 0).length =
        (l.filter fun p => g p.1 p.2 = 0).length + if g p.1 p.2 = 0 then 1 else 0 := fun g => by
      rw [List.filter_cons]; split_ifs <;> simp_all
    simp only [this, Finset.sum_add_distrib, mul_add, ih, card_friends, List.length_cons, mul_one]

theorem length_twos (v : ℕ) : 2 * (twos v).length + v = v * v := by
  have h1 : (twos v).length = ∑ a : Fin v, ∑ b : Fin v, if a < b then 1 else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.card_filter, twos, ← List.toFinset_card_of_nodup]
    · congr 1; ext ⟨a, b⟩; simp
    · exact ((List.nodup_finRange v).product (List.nodup_finRange v)).filter _
  have h2 : (twos v).length = ∑ a : Fin v, ∑ b : Fin v, if b < a then 1 else 0 := by
    rw [h1, Finset.sum_comm]
  have h3 : ∑ a : Fin v, ∑ b : Fin v, ((if a < b then 1 else 0) + (if b < a then 1 else 0) +
      if a = b then 1 else 0) = v * v := by
    have : ∀ a b : Fin v, ((if a < b then 1 else 0) + (if b < a then 1 else 0) +
        if a = b then 1 else 0) = 1 := fun a b => by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp
      · simp [h, h.ne', h.not_gt]
    simp [this]
  simp only [Finset.sum_add_distrib, ← h1, ← h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  omega

theorem length_pairs {v : ℕ} (g : Group v) : 2 * (pairsOf g).length ≤ v * v := by
  have h1 := length_twos v
  have h2 := List.length_filter_le (fun p : Fin v × Fin v => decide (g p.1 p.2 = 0)) (twos v)
  rw [pairsOf, List.length_map]; omega

/-- The program's bound for `v` people and `m` pairs of friends. -/
theorem bound (v m : ℕ) (hm : 2 * m ≤ v * v) : v * perPerson v m + v.log2 + 8 ≤
    v * (57 + 9 * v.log2) * m + (v * v + v * (36 + 6 * v.log2) + v.log2 + 8) := by
  have hl : m.log2 ≤ 2 * v.log2 := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact Nat.zero_le _
    · refine Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr ?_)
      have h1 := Nat.lt_log2_self (n := v)
      have h2 := Nat.mul_le_mul h1.le h1.le
      rw [← pow_add, show v.log2 + 1 + (v.log2 + 1) = 2 * v.log2 + 1 + 1 by ring, pow_succ] at h2
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · omega
      · have := Nat.mul_lt_mul'' h1 h1
        rw [← pow_add, show v.log2 + 1 + (v.log2 + 1) = 2 * v.log2 + 1 + 1 by ring, pow_succ] at this
        rw [Nat.succ_eq_add_one]; omega
  calc _ ≤ v * (m * ((28 + 2 * (2 * v.log2) + v.log2) + (29 + 2 * (2 * v.log2))) + v + 36 +
        2 * v.log2 + 2 * (2 * v.log2)) + v.log2 + 8 := by
        simp only [perPerson, perMark, perLook]; gcongr
    _ = _ := by ring

/-- 16 times the average over all groups of v people. -/
theorem mean (v : ℕ) : 16 * ∑ g : Group v, (v * perPerson v (pairsOf g).length + v.log2 + 8) ≤
    Fintype.card (Group v) *
      (Lists.polyAt [128, 576, 0, 57] v + Lists.polyAt [16, 96, 0, 9] v * v.log2) := by
  have h1 := sum_friends (twos v)
  have h2 := length_twos v
  have h3 : ∀ g : Group v, ((twos v).filter fun p => g p.1 p.2 = 0).length = (pairsOf g).length :=
    fun g => by rw [pairsOf, List.length_map]
  simp only [h3] at h1
  refine le_trans (Nat.mul_le_mul_left 16 (Finset.sum_le_sum fun g _ => bound v _ (length_pairs g))) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  generalize ∑ g : Group v, (pairsOf g).length = s at h1 ⊢
  generalize Fintype.card (Group v) = c at h1 ⊢
  generalize (twos v).length = l at h1 h2
  generalize v.log2 = b
  calc 16 * (v * (57 + 9 * b) * s + c * (v * v + v * (36 + 6 * b) + b + 8))
      = 2 * (v * (57 + 9 * b)) * (8 * s) + 16 * (c * (v * v + v * (36 + 6 * b) + b + 8)) := by ring
    _ = c * ((v * (57 + 9 * b)) * (2 * l) + 16 * (v * v + v * (36 + 6 * b) + b + 8)) := by
        rw [h1]; ring
    _ ≤ c * ((v * (57 + 9 * b)) * (2 * l + v) + 16 * (v * (36 + 6 * b) + b + 8)) := by
        refine Nat.mul_le_mul_left c ?_
        nlinarith [Nat.zero_le (v * v * b), Nat.zero_le (v * v)]
    _ = _ := by rw [h2]; simp only [Lists.polyAt]; ring

/-- The reference program takes at most 206,659 steps on average. -/
theorem reference_certified : Certified problem reference 206659 1 :=
  Sized.certify (fun x => x.1 * perPerson x.1 (pairsOf x.2).length + x.1.log2 + 8) 16
    [128, 576, 0, 57] [16, 96, 0, 9] 6 (by decide +kernel) (by decide +kernel) trivial
    (fun x => spec x.1 _ (pairs_in x.2)) mean (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-friends"
  title := "Are three people all friends with each other?"
  summary := "The program takes a number v of people, who are numbered 0, 1, ..., v - 1, and a \
    vector of the pairs of friends among them. Each pair is a vector of two people, the smaller \
    number first, and is there once. The program returns #t if some three people are all \
    friends with each other, and #f otherwise. The mean of v is 16: v has probability (1/17) * \
    (16/17)^v. Any two people are friends with probability 1/8, independently of all others."
  budget := 2000000
  sample := [.int 3, .vec [.nums [0, 1], .nums [1, 2]]]

end BetterBound.Problems.ThreeFriends
