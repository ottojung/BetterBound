import BetterBound.Problems.ErdosStraus.Task

/-!
# Why it is enough to search the pairs a, b with a ≤ n and b ≤ c

With p = 4a - n and q = na, what is left of 4/n after 1/a is p/q, so the question is whether
1/b + 1/c = p/q for some b and c. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

/-- 1/b + 1/c = p/q, with the fractions cleared. -/
def Pair (p q b c : Nat) : Prop := 0 < b ∧ 0 < c ∧ p * b * c = q * (b + c)

/-- 1/a and the pair b, c together make 4/n. -/
theorem splits_iff {n a b c : Nat} (ha : 0 < a) (hn : n ≤ 4 * a) :
    Splits n a b c ↔ Pair (4 * a - n) (n * a) b c := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 * a - n = p by omega]
  unfold Splits Pair
  constructor
  · rintro ⟨-, hb, hc, h⟩
    rw [hp] at h
    exact ⟨hb, hc, by grind⟩
  · rintro ⟨hb, hc, h⟩
    refine ⟨ha, hb, hc, ?_⟩
    rw [hp]; grind

/-- 4/n is such a sum if and only if one is found in the search. -/
theorem representable_iff {n : Nat} (hn : 0 < n) : Representable n ↔
    ∃ a, n < 4 * a ∧ a ≤ n ∧ ∃ b c, b ≤ c ∧ Pair (4 * a - n) (n * a) b c := by
  constructor
  · -- a sorted sum is found
    have key (a b c : Nat) (h : Splits n a b c) (hab : a ≤ b) (hbc : b ≤ c) :
        ∃ a, n < 4 * a ∧ a ≤ n ∧ ∃ b c, b ≤ c ∧ Pair (4 * a - n) (n * a) b c := by
      have ⟨ha, hb, hc, he⟩ := h
      have hb0 : 0 < b * c := Nat.mul_pos hb hc
      have h1 : 0 < n * (a * c) := Nat.mul_pos hn (Nat.mul_pos ha hc)
      have h2 : a * c ≤ b * c := Nat.mul_le_mul_right _ hab
      have h3 : a * b ≤ b * c := by
        rw [Nat.mul_comm b c]; exact Nat.mul_le_mul_right _ (Nat.le_trans hab hbc)
      have h4 : n * (b * c) < 4 * a * (b * c) := by
        rw [← Nat.mul_assoc (4 * a), he, Nat.mul_add, Nat.mul_add]; omega
      have h5 : 4 * a * (b * c) ≤ 3 * n * (b * c) := by
        rw [← Nat.mul_assoc (4 * a), he, Nat.mul_comm 3 n, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      have h6 := Nat.lt_of_mul_lt_mul_right h4
      have h7 := Nat.le_of_mul_le_mul_right h5 hb0
      exact ⟨a, h6, by omega, b, c, hbc, (splits_iff ha (by omega)).mp h⟩
    have swap₁ {a b c : Nat} : Splits n a b c → Splits n b a c :=
      fun ⟨ha, hb, hc, he⟩ => ⟨hb, ha, hc, by grind⟩
    have swap₂ {a b c : Nat} : Splits n a b c → Splits n a c b :=
      fun ⟨ha, hb, hc, he⟩ => ⟨ha, hc, hb, by grind⟩
    rintro ⟨a, b, c, h⟩
    by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
    · exact key a b c h hab hbc
    · omega
    · exact key a c b (swap₂ h) hac (by omega)
    · exact key c a b (swap₁ (swap₂ h)) (by omega) hab
    · exact key b a c (swap₁ h) (by omega) hac
    · exact key b c a (swap₂ (swap₁ h)) hbc (by omega)
    · omega
    · exact key c b a (swap₁ (swap₂ (swap₁ h))) (by omega) (by omega)
  · rintro ⟨a, h1, -, b, c, -, h⟩
    exact ⟨a, b, c, (splits_iff (by omega) (by omega)).mpr h⟩

variable {p q b : Nat}

/-- While p/q is at most 1/b, b is in no pair. -/
theorem not_pair_of_le (hq : 0 < q) (h : p * b ≤ q) (c : Nat) : ¬ Pair p q b c := by
  rintro ⟨h1, h2, h3⟩
  have h4 := Nat.mul_le_mul_right c h
  have h5 := Nat.mul_pos hq h1
  rw [h3, Nat.mul_add] at h4
  omega

/-- After that, the only c for b is `q b / (p b - q)`, if that is a whole number. -/
theorem pair_iff (hb : 0 < b) (hq : 0 < q) (_ : q < p * b) (c : Nat) :
    Pair p q b c ↔ q * b = (p * b - q) * c := by
  have h1 := Nat.mul_pos hq hb
  rw [Nat.sub_mul]
  constructor
  · rintro ⟨-, -, h3⟩; rw [h3, Nat.mul_add]; omega
  · intro h3
    refine ⟨hb, Nat.pos_of_ne_zero fun h0 => by subst h0; omega, ?_⟩
    rw [Nat.mul_add]; omega

/-- When 2/b is less than p/q, neither b nor a larger number is the smaller one of a pair. -/
theorem not_pair_of_lt (h : 2 * q < p * b) {b' c : Nat} (hb : b ≤ b') (hc : b' ≤ c) :
    ¬ Pair p q b' c := by
  rintro ⟨h1, h2, h3⟩
  have h4 := Nat.mul_le_mul_left p hb
  have h5 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h h4) h2
  have h6 := Nat.mul_le_mul_left q hc
  rw [h3, Nat.mul_add, Nat.mul_assoc] at h5
  omega

end BetterBound.Problems.ErdosStraus
