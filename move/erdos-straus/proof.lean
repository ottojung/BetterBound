import BetterBound.Problems.ErdosStraus
import BetterBound.Certify
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The starting program for `erdos-straus`

With p = 4a - n and q = na, what is left of 4/n after 1/a is p/q, so the question is whether
1/b + 1/c = p/q for some b and c.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.ErdosStraus

namespace Submission

open Real (log)

section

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

end

/-!
# The program for `erdos-straus`

It tries every a up to n, and for each a every b until c would be below b. This file uses only
Lean's core library.
-/

section

def program : Program := scheme_file! "program.scm"

/-! ## What is counted -/

/-- For how many b the program looks for c. -/
def tries (p q : Nat) : Nat := 2 * q / p

/-- How often `den` is taken away in all for `k` of these b, from `b` on. -/
def takes (p q b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => q * b / (p * b - q) + takes p q (b + 1) k

/-- The sum of `f a` for `k` numbers a, from `a` on. -/
def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f a + sumFrom f (a + 1) k

/-- `tries` and `takes` for one a. -/
def triesAt (n a : Nat) : Nat := tries (4 * a - n) (n * a)
def takesAt (n a : Nat) : Nat := takes (4 * a - n) (n * a) 1 (triesAt n a)

/-! What each costs, when `l` is the logarithm of the largest number. -/

def perTake (l : Nat) : Nat := 13 + 2 * l
def perTry (l : Nat) : Nat := 39 + 5 * l
def perA (l : Nat) : Nat := 40 + 6 * l

/-! ## The program does that -/

/-- The digits of two numbers together are not many more than those of their product. -/
theorem log2_add_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) : a.log2 + b.log2 ≤ (a * b).log2 := by
  rw [Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos ha hb)), Nat.pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) (Nat.log2_self_le (by omega))

variable {H : Heap} {M : Nat}

/-- The logarithm of d and that of `count` are together at most that of `M`, because the
product stays below `M`. -/
theorem divide_spec (d x c t : Nat) (hd : 0 < d) (hx : x ≤ M) (hc : d * (c + x / d) ≤ M) :
    Calls program 0 [.int x, .int d, .int c] ⟨H, t⟩ fun v s =>
      v = .int (if d ∣ x then c + x / d else 0 : Nat) ∧ s.heap = H ∧
        s.steps ≤ t + x / d * perTake M.log2 + M.log2 + 10 := by
  induction x using Nat.strongRecOn generalizing c t with
  | _ x ih =>
    by_cases h : x < d
    · have h1 : shorter x d ≤ M.log2 := shorter_log (by omega)
      enter [h]
      split
      · next h0 => exact ⟨by simp [h0], by omega⟩
      · next h0 =>
        refine ⟨?_, by omega⟩
        rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) h)]; rfl
    · have hq : x / d = (x - d) / d + 1 := Nat.div_eq_sub_div hd (by omega)
      have h1 : shorter x d ≤ d.log2 := shorter_log (by omega)
      have h2 : longest x d (x - d) ≤ M.log2 := longest_log (by omega) (by omega) (by omega)
      have h3 : longest c 1 (c + 1 : Nat) ≤ (c + 1).log2 :=
        longest_log (by omega) (by omega) (by omega)
      have h4 : d.log2 + (c + 1).log2 ≤ M.log2 :=
        Nat.le_trans (log2_add_le hd (by omega)) (log2_mono
          (Nat.le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_left (hq ▸ Nat.succ_pos _) c)) hc))
      have h5 : x / d * perTake M.log2 =
        (x - d) / d * perTake M.log2 + (13 + 2 * M.log2) := by rw [hq]; exact Nat.succ_mul ..
      enter [h]
      rw [show (x : Int) - d = (x - d : Nat) by omega] at h2 ⊢
      refine (ih (x - d) (by omega) (c + 1) _ (by omega) (by
        rwa [Nat.add_assoc, Nat.add_comm 1, ← hq])).mono
          fun v s ⟨h6, h7, h8⟩ => ⟨?_, h7, by omega⟩
      have h9 : d ∣ x - d ↔ d ∣ x := Nat.dvd_sub_iff_left (by omega) (Nat.dvd_refl d)
      rw [h6, hq]; simp only [h9, Nat.add_assoc, Nat.add_comm 1]

/-- The answer is a vector with these cells. -/
def Gives (H : Heap) (v : Val) (cells : List Val) : Prop :=
  ∃ id, v = .vec id ∧ H[id]? = some cells

theorem find_b_spec {p q : Nat} (a : Nat) (hp : 0 < p) (hq : 0 < q) (hM : 3 * (q * q) + p ≤ M)
    (k b t : Nat) (hb : 0 < b) (hk : 2 * q < p * (b + k)) :
    Calls program 1 [.int p, .int q, .int a, .int b, .int (q * b : Nat), .int ((p * b : Nat) - q)]
      ⟨H, t⟩ fun v s =>
        ((∃ b c : Nat, Pair p q b c ∧ Gives s.heap v [.int a, .int b, .int c]) ∨
          ((∀ b' c, b ≤ b' → b' ≤ c → ¬ Pair p q b' c) ∧ Gives s.heap v [])) ∧
        s.steps ≤ t + k * perTry M.log2 + takes p q b k * perTake M.log2 + M.log2 + 6 := by
  have hqq : q ≤ q * q := Nat.le_mul_of_pos_right q hq
  have h1 : shorter q ((p * b : Nat) - q) ≤ M.log2 := shorter_log (by omega)
  have over (h : (q : Int) < (p * b : Nat) - q) (b' c : Nat) (h2 : b ≤ b') (h3 : b' ≤ c) :
      ¬ Pair p q b' c := not_pair_of_lt (by omega) h2 h3
  induction k generalizing b t with
  | zero =>
    rw [Nat.add_zero] at hk
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨.inr ⟨over (by omega), _, rfl, by simp⟩, by omega⟩
  | succ k ih =>
    by_cases h : (q : Int) < (p * b : Nat) - q
    · enter [h]
      exact ⟨.inr ⟨over h, _, rfl, by simp⟩, by omega⟩
    -- the numbers are not too large
    have hb1 : b ≤ p * b := Nat.le_mul_of_pos_left b hp
    have hb2 : q * (b + 1) ≤ q * (2 * q + 1) := Nat.mul_le_mul_left q (by omega)
    have hb3 : q * (2 * q + 1) = 2 * (q * q) + q := by grind
    have hb4 : q * (b + 1) = q * b + q := Nat.mul_succ ..
    have hb5 : p * (b + 1) = p * b + p := Nat.mul_succ ..
    have h2 : longest b 1 (b + 1 : Nat) ≤ M.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : longest (q * b : Nat) q (q * b + q : Nat) ≤ M.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h4 : longest ((p * b : Nat) - q) p ((p * b : Nat) - q + p) ≤ M.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h5 : (k + 1) * perTry M.log2 = k * perTry M.log2 + (39 + 5 * M.log2) := Nat.succ_mul ..
    have h6 : takes p q b (k + 1) * perTake M.log2 =
      q * b / (p * b - q) * perTake M.log2 + takes p q (b + 1) k * perTake M.log2 := Nat.add_mul ..
    -- b is in no pair: go on
    have next (t' : Nat) (ht : t' ≤ t + (39 + 5 * M.log2) +
          q * b / (p * b - q) * perTake M.log2) (hn : ∀ c, ¬ Pair p q b c) :
        Calls program 1 [.int p, .int q, .int a, .int (b + 1 : Nat), .int (q * b + q : Nat),
          .int ((p * b : Nat) - q + p)] ⟨H, t'⟩ fun v s =>
          ((∃ b c : Nat, Pair p q b c ∧ Gives s.heap v [.int a, .int b, .int c]) ∨
            ((∀ b' c, b ≤ b' → b' ≤ c → ¬ Pair p q b' c) ∧ Gives s.heap v [])) ∧
          s.steps ≤ t + ((k + 1) * perTry M.log2 + (takes p q b (k + 1) * perTake M.log2 +
            (M.log2 + 6))) := by
      have := ih (b + 1) t' (by omega) (by rwa [Nat.add_assoc, Nat.add_comm 1])
        (shorter_log (by omega)) fun h b' c => not_pair_of_lt (by omega)
      rw [hb4, hb5, show ((p * b + p : Nat) : Int) - q = (p * b : Nat) - q + p by omega] at this
      refine this.mono fun v s ⟨h7, h8⟩ => ⟨h7.imp_right fun ⟨h9, h10⟩ => ⟨fun b' c h11 => ?_, h10⟩,
        by omega⟩
      by_cases h0 : b' = b
      · exact fun _ => h0 ▸ hn c
      · exact h9 b' c (by omega)
    enter [h]
    split
    · next hd =>
      rw [show ((p * b : Nat) : Int) - q = (p * b - q : Nat) by omega] at h1 h4 next ⊢
      refine (divide_spec (M := M) (p * b - q) (q * b) 0 _ (by omega) (by omega) (by
        rw [Nat.zero_add]; exact Nat.le_trans (Nat.mul_div_le _ _) (by omega))).mono ?_
      rintro _ ⟨_, _⟩ ⟨rfl, rfl, h7⟩
      simp only at h7
      simp only [cast_add] at h4 next
      step
      split
      · next hdvd =>
        rw [ite_eq_right (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hq hb) hdvd)
          (by omega)))]
        exact ⟨.inl ⟨b, _, (pair_iff hb hq (by omega) _).mpr (Nat.mul_div_cancel' hdvd).symm,
          _, rfl, get_last⟩, by omega⟩
      · next hdvd =>
        rw [ite_eq_left rfl]
        exact next _ (by omega) fun c hc => hdvd ⟨c, (pair_iff hb hq (by omega) c).mp hc⟩
    · next hd =>
      exact next _ (by omega) (not_pair_of_le hq (by omega))

/-- The largest number in a run is at most this. -/
def largest (n : Nat) : Nat := 8 * n ^ 4

theorem find_a_spec (n : Nat) (hn : 0 < n) (k a t : Nat) (ha : 0 < a) (hk : a + k = n + 1) :
    Calls program 2 [.int n, .int a, .int ((4 * a : Nat) - n), .int (n * a : Nat)]
      ⟨H, t⟩ fun v s =>
        ((∃ a b c : Nat, Splits n a b c ∧ Gives s.heap v [.int a, .int b, .int c]) ∨
          ((∀ a', a ≤ a' → n < 4 * a' → a' ≤ n → ∀ b c, b ≤ c →
            ¬ Pair (4 * a' - n) (n * a') b c) ∧ Gives s.heap v [])) ∧
        s.steps ≤ t + sumFrom (triesAt n) a k * perTry (largest n).log2 +
          sumFrom (takesAt n) a k * perTake (largest n).log2 + k * perA (largest n).log2 +
          (largest n).log2 + 6 := by
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hn4 : n * n ≤ n * n * (n * n) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hn)
  have hl : largest n = 8 * (n * n * (n * n)) := by unfold largest; grind
  generalize largest n = M at *
  have h1 : shorter n a ≤ M.log2 := shorter_log (by omega)
  induction k generalizing H a t with
  | zero =>
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨.inr ⟨fun a' _ _ => by omega, _, rfl, get_last⟩, by omega⟩
  | succ k ih =>
    have hq1 : n * a ≤ n * n := Nat.mul_le_mul_left n (by omega)
    have hq2 : n * a * (n * a) ≤ n * n * (n * n) := Nat.mul_le_mul hq1 hq1
    have hq3 : n * (a + 1) = n * a + n := Nat.mul_succ ..
    have h2 : longest a 1 (a + 1 : Nat) ≤ M.log2 := longest_log (by omega) (by omega) (by omega)
    have h3 : longest ((4 * a : Nat) - n) 4 ((4 * a : Nat) - n + 4) ≤ M.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h4 : longest (n * a : Nat) n (n * a + n : Nat) ≤ M.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h5 : longest ((4 * a : Nat) - n) (n * a : Nat) ((4 * a : Nat) - n - (n * a : Nat)) ≤
      M.log2 := longest_log (by omega) (by omega) (by omega)
    have h6 : (k + 1) * perA M.log2 = k * perA M.log2 + (40 + 6 * M.log2) := Nat.succ_mul ..
    have h7 : sumFrom (triesAt n) a (k + 1) * perTry M.log2 =
      triesAt n a * perTry M.log2 + sumFrom (triesAt n) (a + 1) k * perTry M.log2 :=
      Nat.add_mul ..
    have h8 : sumFrom (takesAt n) a (k + 1) * perTake M.log2 =
      takesAt n a * perTake M.log2 +
        sumFrom (takesAt n) (a + 1) k * perTake M.log2 := Nat.add_mul ..
    -- a is in no sum: go on
    have next (H' : Heap) (t' : Nat) (ht : t' ≤ t + (40 + 6 * M.log2) +
          triesAt n a * perTry M.log2 +
          takesAt n a * perTake M.log2)
        (h : n < 4 * a → ∀ b c, b ≤ c → ¬ Pair (4 * a - n) (n * a) b c) :
        Calls program 2 [.int n, .int (a + 1 : Nat), .int ((4 * a : Nat) - n + 4),
          .int (n * a + n : Nat)] ⟨H', t'⟩ fun v s =>
          ((∃ a b c : Nat, Splits n a b c ∧ Gives s.heap v [.int a, .int b, .int c]) ∨
            ((∀ a', a ≤ a' → n < 4 * a' → a' ≤ n → ∀ b c, b ≤ c →
              ¬ Pair (4 * a' - n) (n * a') b c) ∧ Gives s.heap v [])) ∧
          s.steps ≤ t + (sumFrom (triesAt n) a (k + 1) * perTry M.log2 +
            (sumFrom (takesAt n) a (k + 1) * perTake M.log2 +
              ((k + 1) * perA M.log2 + (M.log2 + 6)))) := by
      have := ih (H := H') (a + 1) t' (by omega) (by omega) (shorter_log (by omega))
      rw [hq3, show ((4 * (a + 1) : Nat) : Int) - n = (4 * a : Nat) - n + 4 by omega] at this
      refine this.mono fun v s ⟨h9, h10⟩ =>
        ⟨h9.imp_right fun ⟨h11, h12⟩ => ⟨fun a' h13 => ?_, h12⟩, by omega⟩
      by_cases h0 : a' = a
      · exact fun h14 _ => h0 ▸ h (h0 ▸ h14)
      · exact h11 a' (by omega)
    enter
    rw [ite_eq_right (by omega)]
    split
    · next hp =>
      have hq : 0 < n * a := Nat.mul_pos hn ha
      have hk' : 2 * (n * a) < (4 * a - n) * (1 + triesAt n a) := by
        rw [Nat.add_comm]; exact Nat.lt_mul_div_succ _ (by omega)
      have := find_b_spec (H := H) (M := M) a (show 0 < 4 * a - n by omega) hq (by omega)
        (triesAt n a) 1
      simp only [Nat.mul_one, show ((4 * a - n : Nat) : Int) = (4 * a : Nat) - n by omega,
        show takes (4 * a - n) (n * a) 1 (triesAt n a) = takesAt n a from rfl] at this
      refine (this _ (by omega) hk').mono ?_
      rintro _ ⟨_, _⟩ ⟨⟨b, c, h9, _, rfl, h10⟩ | ⟨h9, _, rfl, h10⟩, h11⟩
      · simp only at h10 h11
        step [h10]
        exact ⟨.inl ⟨a, b, c, (splits_iff ha (by omega)).mpr h9, _, rfl, h10⟩, by omega⟩
      · simp only at h10 h11
        step [h10]
        exact next _ _ (by omega) fun _ b c hbc => by
          by_cases h0 : 1 ≤ b
          · exact h9 b c h0 hbc
          · exact fun h => h0 h.1
    · next hp =>
      exact next _ _ (by omega) fun h => by omega

/-- What the program costs on `n`. -/
def cost (n : Nat) : Nat := sumFrom (triesAt n) 1 n * perTry (largest n).log2 +
  sumFrom (takesAt n) 1 n * perTake (largest n).log2 + n * perA (largest n).log2

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) (hn : 0 < n) : program.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ cost n + 2 * (largest n).log2 + 14 := by
  have h1 : longest 4 n (4 - n) ≤ (largest n).log2 := by
    have : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
    exact longest_log (by unfold largest; omega) (by unfold largest; omega)
      (by unfold largest; omega)
  have := find_a_spec (H := []) n hn n 1
  simp only [Nat.mul_one] at this
  simp only [Program.Answers, args, putAll, Data.put]
  show Calls program 3 _ _ _
  enter
  refine (this _ (by omega) (by omega)).mono ?_
  rintro _ ⟨_, _⟩ ⟨⟨a, b, c, h2, _, rfl, h3⟩ | ⟨h2, _, rfl, h3⟩, h4⟩
  · exact ⟨.nums [a, b, c], ⟨_, _, rfl, h3, showsAll_nats _ [a, b, c]⟩, .inl ⟨a, b, c, h2, rfl⟩,
      by simp only [cost] at h4 ⊢; omega⟩
  · refine ⟨.nums [], ⟨_, _, rfl, h3, showsAll_nats _ []⟩, .inr ⟨fun h => ?_, rfl⟩,
      by simp only [cost] at h4 ⊢; omega⟩
    obtain ⟨a, h5, h6, b, c, h7, h8⟩ := (representable_iff hn).mp h
    exact h2 a (by omega) h5 h6 b c h7 h8

end

/-!
# How much `erdos-straus` does in all

With p = 4a - n and q = na, `den` goes through numbers that are p apart, and `num / den` is
q/p + q²/(p den). So the sums over b, and then over a, are sums of 1/x for numbers x that are
the same distance apart. A logarithm is at least as large as such a sum.
-/

section

/-- 1/x is at most what the logarithm grows by up to x, divided by the distance. -/
theorem inv_le_log {x p : ℝ} (hp : 0 < p) (hx : 0 < x) :
    1 / (x + p) ≤ (log (x + p) - log x) / p := by
  rw [← Real.log_div (by linarith) (by linarith), le_div_iff₀ hp]
  refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp; ring

/-- 7/10 is a little more than the natural logarithm of 2. -/
theorem log_le {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ k) : log x ≤ 7 / 10 * k := by
  calc log x ≤ log (2 ^ k) := Real.log_le_log hx h
    _ = k * log 2 := by rw [Real.log_pow]
    _ ≤ k * (7 / 10) := by gcongr; linarith [Real.log_two_lt_d9]
    _ = _ := by ring

/-! ## The sum over b -/

section
variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
include hp hq

/-- One b, whose `den` is `x`. -/
theorem num_div_den_le (b : ℕ) {x : ℝ} (hx : 0 < x) (h : (p : ℝ) * b - q = x) :
    ((q * b / (p * b - q) : ℕ) : ℝ) ≤ q / p * (1 + q * (1 / x)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : q ≤ p * b := by
    have : (q : ℝ) ≤ p * b := by linarith
    exact_mod_cast this
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  have hb : (b : ℝ) = (x + q) / p := by field_simp; linarith
  rw [Nat.cast_sub h1]; push_cast; rw [h, hb]; field_simp

/-- From a b on whose `den` is `x + p`. -/
theorem takes_le_log (k : ℕ) : ∀ (b : ℕ) (x : ℝ), 0 < x → (p : ℝ) * b - q = x + p →
    (takes p q b k : ℝ) ≤ q / p * (k + q / p * (log (x + p * k) - log x)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  induction k with
  | zero => intro b x _ _; simp [takes]
  | succ k ih =>
    intro b x hx h
    have h1 := ih (b + 1) (x + p) (by linarith) (by push_cast; linarith)
    have h2 := num_div_den_le hp hq b (by linarith) h
    have h3 : (q : ℝ) * (1 / (x + p)) ≤ q / p * (log (x + p) - log x) := by
      calc _ ≤ q * ((log (x + p) - log x) / p) := by
            exact mul_le_mul_of_nonneg_left (inv_le_log hp0 hx) (by positivity)
        _ = _ := by ring
    have h4 : (q : ℝ) / p * (1 + q * (1 / (x + p))) ≤
        q / p * (1 + q / p * (log (x + p) - log x)) := by gcongr
    simp only [takes]
    push_cast
    rw [show x + p + (p : ℝ) * k = x + p * (k + 1) by ring] at h1
    linarith

/-- All b up to 2q/p. -/
theorem takes_le (k : ℕ) : ∀ b : ℕ, p * b ≤ q + p → p * (b + k) ≤ 2 * q + p →
    (takes p q b k : ℝ) ≤ q / p * (1 + q + q / p * (1 + log q)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlq : 0 ≤ log q := Real.log_natCast_nonneg q
  induction k with
  | zero => intro b _ _; simp only [takes, Nat.cast_zero]; positivity
  | succ k ih =>
    intro b h1 h2
    simp only [takes]
    by_cases h : p * b ≤ q
    · rw [Nat.sub_eq_zero_of_le h, Nat.div_zero, Nat.zero_add]
      exact ih (b + 1) (by rw [Nat.mul_succ]; omega) (by rwa [Nat.add_assoc, Nat.add_comm 1])
    · have h3 : (1 : ℝ) ≤ p * b - q := by
        have : (q + 1 : ℝ) ≤ p * b := by exact_mod_cast Nat.lt_of_not_le h
        linarith
      have h4 : (p : ℝ) * (b + k) ≤ 2 * q := by
        have : p * (b + k) + p ≤ 2 * q + p := by rwa [← Nat.mul_succ]
        exact_mod_cast Nat.le_of_add_le_add_right this
      have h5 := takes_le_log hp hq k (b + 1) (p * b - q) (by linarith) (by push_cast; ring)
      have h6 := num_div_den_le hp hq b (by linarith) rfl
      have h7 : (k : ℝ) ≤ q / p := by
        rw [le_div_iff₀ hp0]; nlinarith
      have h8 : log ((p : ℝ) * b - q + p * k) - log (p * b - q) ≤ log q := by
        have := Real.log_le_log (show 0 < (p : ℝ) * b - q + p * k by positivity)
          (show (p : ℝ) * b - q + p * k ≤ q by linarith)
        linarith [Real.log_nonneg h3]
      have h9 : 1 / ((p : ℝ) * b - q) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h3
      push_cast
      calc _ ≤ (q : ℝ) / p * (1 + q * (1 / (p * b - q))) + q / p * (k + q / p *
            (log (p * b - q + p * k) - log (p * b - q))) := add_le_add h6 h5
        _ ≤ (q : ℝ) / p * (1 + q * 1) + q / p * (q / p + q / p * log q) := by gcongr
        _ = _ := by ring

end

/-! ## The sum over a -/

/-- The sum of `A + B p + C / p + D / p²` over all a up to n with p = 4a - n above 0. -/
theorem sumFrom_le {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h0 : ∀ a, 4 * a ≤ n → f a = 0)
    (h1 : ∀ (a : ℕ) (p : ℝ), a ≤ n → 0 < p → 4 * (a : ℝ) - n = p →
      (f a : ℝ) ≤ A + B * p + C * (1 / p) + D * (1 / p ^ 2)) :
    (sumFrom f 1 n : ℝ) ≤ A * (3 * n / 4 + 1) + B * (9 * n ^ 2 / 8 + 3 * n / 2 + 4) +
      C * (1 + log (3 * n) / 4) + D * (5 / 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- from an a on that is not the first with p above 0
  have later (k : ℕ) : ∀ (a : ℕ) (x : ℝ), a + k ≤ n + 1 → 0 < x →
      4 * (a : ℝ) - n = x + 4 →
      (sumFrom f a k : ℝ) ≤ A * k + B * (((x + 4 * k) ^ 2 - x ^ 2) / 8 + 2 * k) +
        C * ((log (x + 4 * k) - log x) / 4) + D * ((1 / x - 1 / (x + 4 * k)) / 4) := by
    induction k with
    | zero => intro a x _ _ _; simp [sumFrom]
    | succ k ih =>
      intro a x ha hx h
      have h2 := ih (a + 1) (x + 4) (by omega) (by linarith) (by push_cast; linarith)
      have h3 := h1 a (x + 4) (by omega) (by linarith) h
      have h4 := mul_le_mul_of_nonneg_left (inv_le_log (p := 4) (by norm_num) hx) hC
      have h5 : 1 / (x + 4) ^ 2 ≤ (1 / x - 1 / (x + 4)) / 4 := by
        rw [div_sub_div _ _ hx.ne' (by linarith), div_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 hD
      simp only [sumFrom]
      push_cast
      rw [show x + 4 + 4 * (k : ℝ) = x + 4 * (k + 1) by ring] at h2
      linarith
  have h2 : 0 ≤ log (3 * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  -- all a
  have all (k : ℕ) : ∀ a : ℕ, 4 * a ≤ n + 4 → a + k = n + 1 →
      (sumFrom f a k : ℝ) ≤ A * (3 * n / 4 + 1) + B * (9 * n ^ 2 / 8 + 3 * n / 2 + 4) +
        C * (1 + log (3 * n) / 4) + D * (5 / 4) := by
    induction k with
    | zero => intro a _ _; simp only [sumFrom, Nat.cast_zero]; positivity
    | succ k ih =>
      intro a h3 h4
      simp only [sumFrom]
      by_cases h : 4 * a ≤ n
      · rw [h0 a h, Nat.zero_add]; exact ih (a + 1) (by omega) (by omega)
      · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le h)
        have hk : (k : ℝ) = n - a := by
          have : (a : ℝ) + (k + 1) = n + 1 := by exact_mod_cast h4
          linarith
        have hx : 4 * (a : ℝ) - n = p + 1 := by
          have : (4 * a : ℝ) = n + p + 1 := by exact_mod_cast hp
          linarith
        have hx4 : (p : ℝ) + 1 ≤ 4 := by exact_mod_cast (by omega : p + 1 ≤ 4)
        have hx1 : (1 : ℝ) ≤ p + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
        generalize (p : ℝ) + 1 = x at hx hx4 hx1
        have h5 := later k (a + 1) x (by omega) (by linarith) (by push_cast; linarith)
        have h6 := h1 a x (by omega) (by linarith) hx
        have h7 : x + 4 * (k : ℝ) = 3 * n := by linarith
        rw [h7] at h5
        have h8 : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; exact hx1
        have h9 : 1 / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        have h10 := Real.log_nonneg hx1
        have h11 : 0 ≤ 1 / (3 * (n : ℝ)) := by positivity
        have h12 : (k : ℝ) ≤ 3 * n / 4 := by linarith
        push_cast
        calc _ ≤ _ := add_le_add h6 h5
          _ = A * (1 + k) + B * (x + ((3 * n) ^ 2 - x ^ 2) / 8 + 2 * k) +
              C * (1 / x + (log (3 * n) - log x) / 4) +
              D * (1 / x ^ 2 + (1 / x - 1 / (3 * n)) / 4) := by ring
          _ ≤ _ := by
              gcongr ?_ + ?_ + ?_ + ?_ <;> refine mul_le_mul_of_nonneg_left ?_ (by assumption)
              · linarith
              · nlinarith
              · linarith
              · linarith
  exact all n 1 (by omega) (by omega)

variable {n : ℕ} (hn : 0 < n)
include hn

theorem log_le_of_pos : log (3 * n) ≤ 7 / 10 * (n.log2 + 3 : ℕ) := by
  have h1 : (n : ℝ) ≤ 2 ^ (n.log2 + 1) := by exact_mod_cast n.lt_log2_self.le
  refine log_le (by positivity) ?_
  rw [show n.log2 + 3 = n.log2 + 1 + 2 by ring, pow_add]; linarith

/-- 6400 times all of `tries`. -/
theorem allTries_le : 6400 * sumFrom (triesAt n) 1 n ≤
    800 * n * (3 * n + 4) + 80 * n ^ 2 * (61 + 7 * n.log2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sumFrom_le hn (triesAt n) (A := n / 2) (B := 0) (C := n ^ 2 / 2) (D := 0)
    (by positivity) le_rfl (by positivity) le_rfl
    (fun a ha => by simp [triesAt, tries, Nat.sub_eq_zero_of_le ha])
    (fun a p han hp ha => by
      have h1 : n ≤ 4 * a := by
        have : (n : ℝ) ≤ 4 * a := by linarith
        exact_mod_cast this
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      push_cast [Nat.cast_sub h1]
      rw [ha, show (a : ℝ) = (p + n) / 4 by linarith]; field_simp; ring)
  have h1 := log_le_of_pos hn
  push_cast at h1
  have h2 : (6400 * sumFrom (triesAt n) 1 n : ℝ) ≤
      800 * n * (3 * n + 4) + 80 * n ^ 2 * (61 + 7 * n.log2) := by
    have h3 : (n : ℝ) ^ 2 / 2 * (1 + log (3 * n) / 4) ≤
      n ^ 2 / 2 * (1 + 7 / 10 * (n.log2 + 3) / 4) := by gcongr
    linarith
  exact_mod_cast h2

/-- 6400 times all of `takes`. -/
theorem allTakes_le : 6400 * sumFrom (takesAt n) 1 n ≤
    (3 * n + 4) * (400 * n + 200 * n ^ 3 + 20 * n ^ 2 * (12 + 7 * n.log2)) +
      50 * n ^ 2 * (9 * n ^ 2 + 12 * n + 32) +
      (61 + 7 * n.log2) * (40 * n ^ 2 + 10 * n ^ 4 + 4 * n ^ 3 * (12 + 7 * n.log2)) +
      100 * n ^ 4 * (12 + 7 * n.log2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let μ : ℝ := (12 + 7 * n.log2) / 5
  have hμ : 0 ≤ μ := by positivity
  have h := sumFrom_le hn (takesAt n) (A := n / 4 + n ^ 3 / 8 + n ^ 2 * μ / 16)
    (B := n ^ 2 / 16) (C := n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) (D := n ^ 4 * μ / 16)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun a ha => by simp [takesAt, triesAt, tries, takes, Nat.sub_eq_zero_of_le ha])
    (fun a p han hp ha => by
      have h1 : n < 4 * a := by
        have : (n : ℝ) < 4 * a := by linarith
        exact_mod_cast this
      have hq : 0 < n * a := Nat.mul_pos hn (by omega)
      have h2 := takes_le (p := 4 * a - n) (by omega) hq (triesAt n a) 1 (by omega) (by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
      have h3 : log (n * a : ℕ) ≤ μ - 1 := by
        have h4 : ((n * a : ℕ) : ℝ) ≤ 2 ^ (2 * (n.log2 + 1)) := by
          rw [two_mul, pow_add]
          exact_mod_cast Nat.mul_le_mul n.lt_log2_self.le (han.trans n.lt_log2_self.le)
        refine (log_le (by exact_mod_cast hq) h4).trans (le_of_eq ?_)
        simp only [μ]; push_cast; ring
      have h4 : ((4 * a - n : ℕ) : ℝ) = p := by rw [Nat.cast_sub h1.le]; push_cast; exact ha
      rw [h4] at h2
      refine h2.trans ?_
      calc _ ≤ ((n * a : ℕ) : ℝ) / p * (1 + (n * a : ℕ) + (n * a : ℕ) / p * μ) := by
            gcongr; linarith
        _ = _ := by
            push_cast; rw [show (a : ℝ) = (p + n) / 4 by linarith]; field_simp; ring)
  have h1 := log_le_of_pos hn
  push_cast at h1
  have h2 : (n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) * (1 + log (3 * n) / 4) ≤
      (n ^ 2 / 4 + n ^ 4 / 16 + n ^ 3 * μ / 8) * (1 + 7 / 10 * (n.log2 + 3) / 4) := by gcongr
  have h3 := h.trans (add_le_add_left (add_le_add_right h2 _) _)
  have h4 : (6400 * sumFrom (takesAt n) 1 n : ℝ) ≤
      (3 * n + 4) * (400 * n + 200 * n ^ 3 + 20 * n ^ 2 * (12 + 7 * n.log2)) +
        50 * n ^ 2 * (9 * n ^ 2 + 12 * n + 32) +
        (61 + 7 * n.log2) * (40 * n ^ 2 + 10 * n ^ 4 + 4 * n ^ 3 * (12 + 7 * n.log2)) +
        100 * n ^ 4 * (12 + 7 * n.log2) := by
    refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq ?_)
    simp only [μ]; ring
  exact_mod_cast h4

end

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- 6400 times the program's bound, with a polynomial for each power of the logarithm. -/
def coefficients : List (List ℕ) := [[166400, 747200, 657320, 126200, 71500],
  [51200, 230400, 254840, 101984, 42130], [0, 0, 17920, 24612, 6160], [0, 0, 0, 1568]]

theorem bound (n : ℕ) (hn : 0 < n) :
    6400 * (cost n + 2 * (largest n).log2 + 14) ≤ Lists.logsAt coefficients n n.log2 := by
  have h1 := allTries_le hn
  have h2 := allTakes_le hn
  have h3 : (largest n).log2 ≤ 4 * n.log2 + 6 := by
    have h4 : largest n < 2 ^ (4 * n.log2 + 7) := by
      have := Nat.pow_lt_pow_left n.lt_log2_self (show 4 ≠ 0 by norm_num)
      calc 8 * n ^ 4 < 8 * (2 ^ (n.log2 + 1)) ^ 4 := by omega
        _ = _ := by rw [← pow_mul]; ring
    have h5 : largest n ≠ 0 := by unfold largest; positivity
    exact Nat.le_of_lt_succ ((Nat.log2_lt h5).mpr h4)
  rw [cost]
  generalize (largest n).log2 = l at *
  generalize sumFrom (triesAt n) 1 n = s at *
  generalize sumFrom (takesAt n) 1 n = t at *
  calc _ = 6400 * s * perTry l + 6400 * t * perTake l + 6400 * (n * perA l + 2 * l + 14) := by ring
    _ ≤ _ := by
      have h6 : perTry l ≤ perTry (4 * n.log2 + 6) := by unfold perTry; omega
      have h7 : perTake l ≤ perTake (4 * n.log2 + 6) := by unfold perTake; omega
      have h8 : 6400 * (n * perA l + 2 * l + 14) ≤
          6400 * (n * perA (4 * n.log2 + 6) + 2 * (4 * n.log2 + 6) + 14) := by
        have : perA l ≤ perA (4 * n.log2 + 6) := by unfold perA; omega
        gcongr
      refine (add_le_add (add_le_add (Nat.mul_le_mul h1 h6) (Nat.mul_le_mul h2 h7)) h8).trans
        (le_of_eq ?_)
      simp only [perTry, perTake, perA, coefficients, Lists.logsAt, Lists.polyAt]; ring

/-- The program takes at most 5,691,991,185,979,237 steps on average. -/
theorem certificate : Certified problem program 5691991185979237 1 :=
  sizedBy.certify_logs 6400 (coefficients.map Lists.succP) 1 1 12 (by decide +kernel)
    (by decide +kernel) trivial
    (fun x : ℕ => (spec (x + 1) (Nat.succ_pos x)).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by
      rw [Lists.logsAt_succP, one_mul]
      exact le_trans (Nat.mul_le_mul_left 6400 h2) (bound (x + 1) (Nat.succ_pos x))⟩)
    (by decide +kernel)

end Submission
