import BetterBound.Problems.ErdosStraus.Task

/-!
# Why a bounded search answers `erdos-straus`

For whole numbers a and b of at least 1, write `D = 4ab - na - nb` and
`N = nab`. Then 4/n = 1/a + 1/b + 1/c exactly when `c * D = N`: clearing the
fractions, `4abc = n(bc + ac + ab)` is the same as `c(4ab - na - nb) = nab`. So
a pair (a, b) can be completed to a solution exactly when D is at least 1 and
divides N (`Good`), and then c is N / D.

And a solution, sorted so that a ≤ b ≤ c, has a ≤ n and b ≤ 2n²:

* `4abc = n(bc + ac + ab) ≤ 3n·bc`, so `4a ≤ 3n`;
* `bc(4a - n) = na(b + c) ≤ 2n·ac`, so `b(4a - n) ≤ 2na`, and `4a - n ≥ 1`.

So searching every a from 1 to n and every b from 1 to 2n² finds a pair exactly
when 4/n is a sum of three such fractions (`representable_iff`). This file uses
only Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

/-- The pair (a, b) can be completed: `D = 4ab - na - nb` is at least 1 and
divides `N = nab`. -/
def Good (n a b : Nat) : Prop :=
  n * a + n * b < 4 * a * b ∧ n * a * b % (4 * a * b - (n * a + n * b)) = 0

instance (n a b : Nat) : Decidable (Good n a b) := by unfold Good; infer_instance

/-- `4abc = n(bc + ac + ab)` is the same as `c · 4ab = c(na + nb) + nab`. -/
theorem splits_eq_iff (n a b c : Nat) :
    4 * a * b * c = n * (b * c + a * c + a * b) ↔ c * (4 * a * b) = c * (n * a + n * b) + n * a * b := by
  constructor <;> intro h <;> grind

/-- A good pair gives a solution, with `c = N / D`. -/
theorem representable_of_good {n a b : Nat} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : Good n a b) : Representable n := by
  obtain ⟨hlt, hmod⟩ := h
  have hdvd := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨c, hc⟩ := hdvd
  have hN : 0 < n * a * b := Nat.mul_pos (Nat.mul_pos hn ha) hb
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hc; omega
    · exact h0
  refine ⟨a, b, c, ha, hb, hc0, (splits_eq_iff n a b c).2 ?_⟩
  have hsub : c * (4 * a * b) - c * (n * a + n * b) = n * a * b := by
    rw [← Nat.mul_sub, Nat.mul_comm, hc]
  have hle : c * (n * a + n * b) ≤ c * (4 * a * b) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Each pair of a solution is good, in whatever order. -/
theorem good_of_splits {n a b c : Nat} (h : Splits n a b c) : Good n a b := by
  obtain ⟨ha, hb, hc, he⟩ := h
  rw [splits_eq_iff] at he
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : 0 < c * (4 * a * b) := Nat.mul_pos hc (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at he; omega
    · exact h0
  have hN : 0 < n * a * b := Nat.mul_pos (Nat.mul_pos hn ha) hb
  have hlt : c * (n * a + n * b) < c * (4 * a * b) := by omega
  have hlt' : n * a + n * b < 4 * a * b := Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨hlt', ?_⟩
  have : n * a * b = c * (4 * a * b - (n * a + n * b)) := by
    rw [Nat.mul_sub]; omega
  rw [this]; exact Nat.mul_mod_left _ _

theorem splits_swap_ab {n a b c : Nat} (h : Splits n a b c) : Splits n b a c := by
  obtain ⟨ha, hb, hc, he⟩ := h
  exact ⟨hb, ha, hc, by grind⟩

theorem splits_swap_bc {n a b c : Nat} (h : Splits n a b c) : Splits n a c b := by
  obtain ⟨ha, hb, hc, he⟩ := h
  exact ⟨ha, hc, hb, by grind⟩

/-- A sorted solution has `a ≤ n` and `b ≤ 2n²`. -/
theorem bounds_of_sorted {n a b c : Nat} (h : Splits n a b c) (hab : a ≤ b) (hbc : b ≤ c) :
    a ≤ n ∧ b ≤ 2 * n * n := by
  obtain ⟨ha, hb, hc, he⟩ := h
  have hbc0 : 0 < b * c := Nat.mul_pos hb hc
  -- `a ≤ n`: `4a · bc = n(bc + ac + ab) ≤ 3n · bc`
  have h1 : a * c ≤ b * c := Nat.mul_le_mul_right _ hab
  have h2 : a * b ≤ b * c := by
    rw [Nat.mul_comm b c]; exact Nat.mul_le_mul_right _ (Nat.le_trans hab hbc)
  have h3 : n * (b * c + a * c + a * b) ≤ n * (3 * (b * c)) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (b * c) * (4 * a) ≤ (b * c) * (3 * n) := by
    have : (b * c) * (4 * a) = 4 * a * b * c := by grind
    have : (b * c) * (3 * n) = n * (3 * (b * c)) := by grind
    omega
  have han : 4 * a ≤ 3 * n := Nat.le_of_mul_le_mul_left h4 hbc0
  refine ⟨by omega, ?_⟩
  -- `b ≤ 2n²`: `c · 4ab = c · nb + na(b + c) ≤ c · (nb + 2na)`
  have h5 : n * a * b ≤ n * a * c := Nat.mul_le_mul_left _ hbc
  have h6 : c * (4 * a * b) ≤ c * (n * b + 2 * (n * a)) := by
    have e1 : c * (4 * a * b) = n * b * c + n * a * c + n * a * b := by grind
    have e2 : c * (n * b + 2 * (n * a)) = n * b * c + 2 * (n * a * c) := by grind
    omega
  have h7 : 4 * a * b ≤ n * b + 2 * (n * a) := Nat.le_of_mul_le_mul_left h6 hc
  -- and `4a > n`, since `4abc > n · bc`
  have h8 : n * (b * c) < 4 * a * b * c := by
    have : 0 < n * (a * c + a * b) ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (Nat.mul_pos h0 (Nat.add_pos_left (Nat.mul_pos ha hc) _))
    rcases this with h0 | h0
    · have : n * (b * c + a * c + a * b) = n * (b * c) + n * (a * c + a * b) := by grind
      omega
    · subst h0
      have : 0 < 4 * a * b * c := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb) hc
      simpa using this
  have h9 : (b * c) * n < (b * c) * (4 * a) := by
    have : (b * c) * (4 * a) = 4 * a * b * c := by grind
    rw [Nat.mul_comm (b * c) n]; omega
  have hn4 : n < 4 * a := Nat.lt_of_mul_lt_mul_left h9
  -- so `b ≤ b (4a - n) = 4ab - nb ≤ 2na ≤ 2n²`
  have h10 : b * n + b ≤ b * (4 * a) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn4
  have h11 : n * a ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  have : b * (4 * a) = 4 * a * b := by grind
  have : b * n = n * b := Nat.mul_comm _ _
  have : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  omega

/-- The search space: 4/n is a sum of three fractions exactly when some pair with
`1 ≤ a ≤ n` and `1 ≤ b ≤ 2n²` is good. -/
theorem representable_iff {n : Nat} (hn : 0 < n) :
    Representable n ↔ ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ 2 * n * n ∧ Good n a b := by
  constructor
  · rintro ⟨a, b, c, h⟩
    -- sort the solution
    have key : ∀ a b c, Splits n a b c → a ≤ b → b ≤ c →
        ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ 2 * n * n ∧ Good n a b := by
      intro a b c h hab hbc
      obtain ⟨h1, h2⟩ := bounds_of_sorted h hab hbc
      exact ⟨a, b, h.1, h1, h.2.1, h2, good_of_splits h⟩
    by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
    · exact key a b c h hab hbc
    · omega
    · exact key a c b (splits_swap_bc h) hac (by omega)
    · exact key c a b (splits_swap_ab (splits_swap_bc h)) (by omega) hab
    · exact key b a c (splits_swap_ab h) (by omega) hac
    · exact key b c a (splits_swap_bc (splits_swap_ab h)) hbc (by omega)
    · omega
    · exact key c b a (splits_swap_ab (splits_swap_bc (splits_swap_ab h))) (by omega) (by omega)
  · rintro ⟨a, b, ha, -, hb, -, h⟩
    exact representable_of_good hn ha hb h

end BetterBound.Problems.ErdosStraus
