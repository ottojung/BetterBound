import BetterBound.Reader
import BetterBound.Problems.ErdosStraus.Pairs

/-!
# The reference program for `erdos-straus`

It tries every a up to n, and for each a every b until c would be below b. This file uses only
Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

/-- The reference program. -/
def reference : Program := scheme! "
; n / d if d divides n, and 0 if not. count is how often d was taken away before
(define (divide n d count)
  (if (< n d)
      (if (= n 0) count 0)
      (divide (- n d) d (+ count 1))))

; find b and c with 1/b + 1/c = p/q. For each b, c is num/den, if that is a whole
; number, where num = q * b and den = p * b - q. When den is above q, c is below b
(define (find-b p q a b num den)
  (if (< q den)
      (vector)
      (let* ((c (if (< 0 den) (divide num den 0) 0)))
        (if (= c 0)
            (find-b p q a (+ b 1) (+ num q) (+ den p))
            (vector a b c)))))

; try a, a + 1, ..., n. What is left of 4/n after 1/a is p/q, where p = 4 * a - n
; and q = n * a
(define (find-a n a p q)
  (if (< n a)
      (vector)
      (let* ((answer (if (< 0 p) (find-b p q a 1 q (- p q)) (vector))))
        (if (= (vector-length answer) 0)
            (find-a n (+ a 1) (+ p 4) (+ q n))
            answer))))

(define (erdos-straus n)
  (find-a n 1 (- 4 n) n))"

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
    Calls reference 0 [.int x, .int d, .int c] ⟨H, t⟩ fun v s =>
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
    Calls reference 1 [.int p, .int q, .int a, .int b, .int (q * b : Nat), .int ((p * b : Nat) - q)]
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
        Calls reference 1 [.int p, .int q, .int a, .int (b + 1 : Nat), .int (q * b + q : Nat),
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
    Calls reference 2 [.int n, .int a, .int ((4 * a : Nat) - n), .int (n * a : Nat)]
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
        Calls reference 2 [.int n, .int (a + 1 : Nat), .int ((4 * a : Nat) - n + 4),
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
theorem spec (n : Nat) (hn : 0 < n) : reference.Answers (args n) fun d k =>
    Correct n d ∧ k ≤ cost n + 2 * (largest n).log2 + 14 := by
  have h1 : longest 4 n (4 - n) ≤ (largest n).log2 := by
    have : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
    exact longest_log (by unfold largest; omega) (by unfold largest; omega)
      (by unfold largest; omega)
  have := find_a_spec (H := []) n hn n 1
  simp only [Nat.mul_one] at this
  simp only [Program.Answers, args, putAll, Data.put]
  show Calls reference 3 _ _ _
  enter
  refine (this _ (by omega) (by omega)).mono ?_
  rintro _ ⟨_, _⟩ ⟨⟨a, b, c, h2, _, rfl, h3⟩ | ⟨h2, _, rfl, h3⟩, h4⟩
  · exact ⟨.nums [a, b, c], ⟨_, _, rfl, h3, showsAll_nats _ [a, b, c]⟩, .inl ⟨a, b, c, h2, rfl⟩,
      by simp only [cost] at h4 ⊢; omega⟩
  · refine ⟨.nums [], ⟨_, _, rfl, h3, showsAll_nats _ []⟩, .inr ⟨fun h => ?_, rfl⟩,
      by simp only [cost] at h4 ⊢; omega⟩
    obtain ⟨a, h5, h6, b, c, h7, h8⟩ := (representable_iff hn).mp h
    exact h2 a (by omega) h5 h6 b c h7 h8

end BetterBound.Problems.ErdosStraus
