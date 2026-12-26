import BetterBound.Reader
import BetterBound.Problems.SumOfThreeSquares.Task

/-!
# The reference program for `sum-of-three-squares`

It tries every first square that fits into n, for each one every second square that fits into
the rest, and then sees whether what is left is a square. The squares are 1, 3, 5, 7, … apart,
so it takes these numbers away one after another. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SumOfThreeSquares

/-- The reference program. -/
def reference : Program := scheme! "
; is n a square? Take away 1, 3, 5, ... and see whether exactly 0 is left
(define (square? n odd)
  (if (< 0 n)
      (square? (- n odd) (+ odd 2))
      (= n 0)))

; try every first square that fits into n. What is left must be a square
(define (two-squares? n odd found)
  (if (< n 0)
      found
      (two-squares? (- n odd) (+ odd 2) (if (square? n 1) #t found))))

; the same, but what is left must be a sum of two squares
(define (three-squares? n odd found)
  (if (< n 0)
      found
      (three-squares? (- n odd) (+ odd 2) (if (two-squares? n 1 #f) #t found))))

(define (sum-of-three-squares n)
  (three-squares? n 1 #f))"

/-! ## Taking squares away -/

/-- Some square, from that of `c` on, leaves a number with `G` of a number, when the square of
`c` leaves `l` of it. -/
def Fits (G : Nat → Prop) (l c : Nat) : Prop := ∃ e, c ≤ e ∧ ∃ r, r + e * e = l + c * c ∧ G r

theorem succ_sq (c : Nat) : (c + 1) * (c + 1) = c * c + (2 * c + 1) := by
  simp only [Nat.succ_mul, Nat.mul_succ]; omega

/-- The square of `c + 1` leaves `2 c + 1` less. -/
theorem fits_next {G : Nat → Prop} {l c : Nat} (h : 2 * c + 1 ≤ l) :
    Fits G l c ↔ G l ∨ Fits G (l - (2 * c + 1)) (c + 1) := by
  have := succ_sq c
  constructor
  · rintro ⟨e, h1, r, h2, h3⟩
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · exact .inr ⟨e, h1, r, by omega, h3⟩
    · exact .inl (by rwa [show l = r by omega])
  · rintro (h1 | ⟨e, h1, r, h2, h3⟩)
    · exact ⟨c, Nat.le_refl _, l, rfl, h1⟩
    · exact ⟨e, by omega, r, by omega, h3⟩

/-- If less than `2 c + 1` is left, no larger square fits. -/
theorem fits_last {G : Nat → Prop} {l c : Nat} (h : l < 2 * c + 1) : Fits G l c ↔ G l := by
  have := succ_sq c
  constructor
  · rintro ⟨e, h1, r, h2, h3⟩
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · have := Nat.mul_le_mul h1 h1; simp only [Nat.succ_eq_add_one] at this; omega
    · rwa [show l = r by omega]
  · exact fun h1 => ⟨c, Nat.le_refl _, l, rfl, h1⟩

/-- `f l` for every number `l` that a square leaves, added up. -/
def walk (f : Nat → Nat) (l c : Nat) : Nat :=
  f l + if 2 * c + 1 ≤ l then walk f (l - (2 * c + 1)) (c + 1) else 0
termination_by l
decreasing_by omega

/-! ## The program does that -/

/-- What a round of `square?` costs, for numbers up to `N`. -/
def inner (N : Nat) : Nat := 12 + N.log2 + (N.log2 + 1) / 2

/-- What a round of the other two loops costs, beside the loop inside it. -/
def outer (N : Nat) : Nat := 25 + 2 * N.log2

/-- Twice the binary digits of an odd number are little more than those of the square. -/
theorem log_odd {N c : Nat} (h : c * c < N) : 2 * (2 * c + 3).log2 ≤ N.log2 + 3 := by
  rcases Nat.lt_or_ge (2 * c + 3).log2 2 with h1 | h1
  · omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
  have h2 := Nat.log2_self_le (n := 2 * c + 3) (by omega)
  rw [hj, Nat.pow_add] at h2
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos j)
  have h3 : 2 ^ (2 * j + 1) ≤ N := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.two_mul j, Nat.pow_add, hq]
    have h4 := Nat.mul_le_mul (show 2 * q + 1 ≤ c by omega) (show 2 * q + 1 ≤ c by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm q] at h4 ⊢; omega
  have := (Nat.le_log2 (by omega)).mpr h3
  omega

/-- The number is a square. -/
def One (r : Nat) : Prop := Fits (fun r => r = 0) r 0

/-- The number is a sum of two squares. -/
def Two (r : Nat) : Prop := Fits One r 0

/-- What a round of `two-squares?` costs when `r` is left. -/
def costOne (N r : Nat) : Nat := outer N + walk (fun _ => inner N) r 0

/-- What a round of `three-squares?` costs when `r` is left. -/
def costTwo (N r : Nat) : Nat := outer N + walk (costOne N) r 0

/-- `square?` finds out whether a square, from that of `c` on, leaves nothing. -/
theorem square_spec {N : Nat} (h : Heap) (l : Nat) : ∀ c t, l + c * c ≤ N →
    Calls reference 0 [.int l, .int (2 * c + 1 : Nat)] ⟨h, t⟩ fun v s =>
      (∃ b, v = .bool b ∧ (b = true ↔ Fits (fun r => r = 0) l c)) ∧ s.heap = h ∧
        s.steps ≤ t + (walk (fun _ => inner N) l c + 6) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c t hN
    have hs := succ_sq c
    rw [walk]
    enter
    split
    · next hl =>
      have hl : 0 < l := by omega
      have hc : c ≤ c * c := by cases c <;> simp [Nat.mul_succ]
      have h1 : longest l (2 * c + 1 : Nat) (l - (2 * c + 1 : Nat)) ≤ N.log2 := by
        rcases Nat.lt_or_ge c 2 with h2 | h2
        · have : longest l (2 * c + 1 : Nat) (l - (2 * c + 1 : Nat)) ≤ (l + c * c).log2 := by
            rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
            · exact longest_log (by omega) (by omega) (by omega)
            · have h3 : l + 1 < 2 ^ ((l + 1).log2 + 1) := Nat.lt_log2_self
              have h4 : 1 ≤ (l + 1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
              have h5 := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ h4)
              have h6 : 2 ^ (1 + 1) = 4 := rfl
              simp only [Nat.mul_one, Nat.succ_eq_add_one] at h5 ⊢
              refine longest_le ?_ ?_ ?_ <;> omega
          exact Nat.le_trans this (log2_mono hN)
        · have := Nat.mul_le_mul_right c h2
          exact longest_log (by omega) (by omega) (by omega)
      have h2 : longest (2 * c + 1 : Nat) 2 (2 * c + 3 : Nat) ≤ (N.log2 + 3) / 2 := by
        have := log_odd (N := N) (c := c) (by omega)
        have := longest_log (a := (2 * c + 1 : Nat)) (b := 2) (c := (2 * c + 3 : Nat)) (n := 2 * c + 3)
          (by omega) (by omega) (by omega)
        omega
      have h3 : inner N = 12 + N.log2 + (N.log2 + 1) / 2 := rfl
      by_cases ho : 2 * c + 1 ≤ l
      · rw [ite_eq_left ho, fits_next ho,
          show (l : Int) - (2 * c + 1 : Nat) = (l - (2 * c + 1) : Nat) by omega]
        rw [show (l : Int) - (2 * c + 1 : Nat) = (l - (2 * c + 1) : Nat) by omega] at h1
        refine (ih _ (by omega) (c + 1) _ (by omega)).mono fun v s ⟨⟨b, h4, h5⟩, h6, h7⟩ =>
          ⟨⟨b, h4, by rw [h5]; simp [show l ≠ 0 by omega]⟩, h6, by omega⟩
      · rw [ite_eq_right ho, fits_last (by omega)]
        enter
        rw [ite_eq_right (by omega)]
        exact ⟨by simp; omega, by omega⟩
    · next hl =>
      obtain rfl : l = 0 := by omega
      rw [fits_last (by omega)]
      exact ⟨by simp, by omega⟩

/-- What a round of the other two loops costs for its own arithmetic. -/
theorem outer_logs {N l c : Nat} (hN : l + c * c ≤ N) :
    longest l (2 * c + 1 : Nat) (l - (2 * c + 1 : Nat)) ≤ N.log2 + 1 ∧
      longest (2 * c + 1 : Nat) 2 (2 * c + 3 : Nat) ≤ N.log2 + 2 := by
  have h1 := Nat.lt_log2_self (n := N)
  have h2 : 2 ^ (N.log2 + 2) = 2 ^ (N.log2 + 1) * 2 := Nat.pow_succ ..
  have h3 : 2 ^ (N.log2 + 3) = 2 ^ (N.log2 + 2) * 2 := Nat.pow_succ ..
  have hc : c ≤ c * c := by cases c <;> simp [Nat.mul_succ]
  exact ⟨longest_le (by omega) (by omega) (by omega), longest_le (by omega) (by omega) (by omega)⟩

/-- `two-squares?` looks whether what is left is a square, after each first square. -/
theorem two_spec {N : Nat} (h : Heap) (l : Nat) : ∀ c f t, l + c * c ≤ N →
    Calls reference 1 [.int l, .int (2 * c + 1 : Nat), .bool f] ⟨h, t⟩ fun v s =>
      (∃ b, v = .bool b ∧ (b = true ↔ f = true ∨ Fits One l c)) ∧ s.heap = h ∧
        s.steps ≤ t + (walk (costOne N) l c + 5) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c f t hN
    obtain ⟨h1, h2⟩ := outer_logs hN
    have h3 : outer N = 25 + 2 * N.log2 := rfl
    have hs := succ_sq c
    have next (g : Bool) (t' : Nat) (hg : g = true ↔ f = true ∨ One l)
        (ht : t' ≤ t + costOne N l) :
        Calls reference 1 [.int (l - (2 * c + 1 : Nat)), .int (2 * c + 3 : Nat), .bool g] ⟨h, t'⟩
          fun v s => (∃ b, v = .bool b ∧ (b = true ↔ f = true ∨ Fits One l c)) ∧ s.heap = h ∧
            s.steps ≤ t + (walk (costOne N) l c + 5) := by
      rw [walk]
      by_cases ho : 2 * c + 1 ≤ l
      · rw [ite_eq_left ho, fits_next ho, ← or_assoc, ← hg,
          show (l : Int) - (2 * c + 1 : Nat) = (l - (2 * c + 1) : Nat) by omega]
        exact (ih _ (by omega) (c + 1) g t' (by omega)).mono fun v s ⟨h4, h5, h6⟩ =>
          ⟨h4, h5, by omega⟩
      · rw [ite_eq_right ho, fits_last (by omega), ← hg]
        enter
        rw [ite_eq_left (by omega)]
        omega
    enter
    rw [ite_eq_right (by omega)]
    refine (square_spec (N := N) h l 0 _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, rfl, h4⟩
    have h5 : costOne N l = outer N + walk (fun _ => inner N) l 0 := rfl
    step
    split
    · next h6 =>
      subst h6
      refine next f _ ⟨.inl, fun h => h.elim id fun h => by simpa using hb.mpr h⟩ ?_
      simp only at h4; omega
    · next h6 =>
      refine next true _ (by simpa using .inr (hb.mp (by simpa using h6))) ?_
      simp only at h4; omega

/-- `three-squares?` does the same with sums of two squares. -/
theorem three_spec {N : Nat} (h : Heap) (l : Nat) : ∀ c f t, l + c * c ≤ N →
    Calls reference 2 [.int l, .int (2 * c + 1 : Nat), .bool f] ⟨h, t⟩ fun v s =>
      (∃ b, v = .bool b ∧ (b = true ↔ f = true ∨ Fits Two l c)) ∧ s.heap = h ∧
        s.steps ≤ t + (walk (costTwo N) l c + 5) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c f t hN
    obtain ⟨h1, h2⟩ := outer_logs hN
    have h3 : outer N = 25 + 2 * N.log2 := rfl
    have hs := succ_sq c
    have next (g : Bool) (t' : Nat) (hg : g = true ↔ f = true ∨ Two l)
        (ht : t' ≤ t + costTwo N l) :
        Calls reference 2 [.int (l - (2 * c + 1 : Nat)), .int (2 * c + 3 : Nat), .bool g] ⟨h, t'⟩
          fun v s => (∃ b, v = .bool b ∧ (b = true ↔ f = true ∨ Fits Two l c)) ∧ s.heap = h ∧
            s.steps ≤ t + (walk (costTwo N) l c + 5) := by
      rw [walk]
      by_cases ho : 2 * c + 1 ≤ l
      · rw [ite_eq_left ho, fits_next ho, ← or_assoc, ← hg,
          show (l : Int) - (2 * c + 1 : Nat) = (l - (2 * c + 1) : Nat) by omega]
        exact (ih _ (by omega) (c + 1) g t' (by omega)).mono fun v s ⟨h4, h5, h6⟩ =>
          ⟨h4, h5, by omega⟩
      · rw [ite_eq_right ho, fits_last (by omega), ← hg]
        enter
        rw [ite_eq_left (by omega)]
        omega
    enter
    rw [ite_eq_right (by omega)]
    refine (two_spec (N := N) h l 0 false _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨b, rfl, hb⟩, rfl, h4⟩
    have hb : b = true ↔ Two l := hb.trans (by simp [Two])
    have h5 : costTwo N l = outer N + walk (costOne N) l 0 := rfl
    step
    split
    · next h6 =>
      subst h6
      refine next f _ ⟨.inl, fun h => h.elim id fun h => by simpa using hb.mpr h⟩ ?_
      simp only at h4; omega
    · next h6 =>
      refine next true _ (by simpa using .inr (hb.mp (by simpa using h6))) ?_
      simp only at h4; omega

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : reference.Answers (args n) fun d t => Correct n d ∧
    t ≤ walk (costTwo n) n 0 + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (three_spec (N := n) [] n 0 false _ (Nat.le_refl n)).mono ?_
  rintro v s ⟨⟨b, rfl, h1⟩, h2, h3⟩
  refine ⟨.bool b, rfl, Data.says_bool (h1.trans ?_), by omega⟩
  simp only [Fits, Two, One, Sum, Nat.zero_le, true_and, Bool.false_eq_true, false_or,
    Nat.mul_zero, Nat.add_zero]
  constructor
  · rintro ⟨a, _, rfl, b, _, rfl, c, r, h, rfl⟩; exact ⟨a, b, c, by omega⟩
  · rintro ⟨a, b, c, h⟩; exact ⟨a, b * b + c * c, by omega, b, c * c, by omega, c, 0, by omega, rfl⟩

end BetterBound.Problems.SumOfThreeSquares
