import BetterBound.Problems.SumOfThreeSquares
import BetterBound.Certify

/-! # The starting program for `sum-of-three-squares`

It tries every first square that fits into n, for each one every second square that fits into
the rest, and then sees whether what is left is a square. The squares are 1, 3, 5, 7, … apart,
so it takes these numbers away one after another.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.SumOfThreeSquares

namespace Submission

def program : Program := scheme_file! "program.scm"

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
    Calls program 0 [.int l, .int (2 * c + 1 : Nat)] ⟨h, t⟩ fun v s =>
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
    Calls program 1 [.int l, .int (2 * c + 1 : Nat), .bool f] ⟨h, t⟩ fun v s =>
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
        Calls program 1 [.int (l - (2 * c + 1 : Nat)), .int (2 * c + 3 : Nat), .bool g] ⟨h, t'⟩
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
    Calls program 2 [.int l, .int (2 * c + 1 : Nat), .bool f] ⟨h, t⟩ fun v s =>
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
        Calls program 2 [.int (l - (2 * c + 1 : Nat)), .int (2 * c + 3 : Nat), .bool g] ⟨h, t'⟩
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
theorem spec (n : Nat) : program.Answers (args n) fun d t => Correct n d ∧
    t ≤ walk (costTwo n) n 0 + 6 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (three_spec (N := n) [] n 0 false _ (Nat.le_refl n)).mono ?_
  rintro v s ⟨⟨b, rfl, h1⟩, h2, h3⟩
  refine ⟨.bool b, rfl, Data.says_bool (h1.trans ?_), by omega⟩
  simp only [Fits, Two, One, SumOfThreeSquares.Sum, Nat.zero_le, true_and, Bool.false_eq_true, false_or,
    Nat.mul_zero, Nat.add_zero]
  constructor
  · rintro ⟨a, _, rfl, b, _, rfl, c, r, h, rfl⟩; exact ⟨a, b, c, by omega⟩
  · rintro ⟨a, b, c, h⟩; exact ⟨a, b * b + c * c, by omega, b, c * c, by omega, c, 0, by omega, rfl⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-! ## The average -/

/-- If `f` is below a line, its sum over what the squares leave is below an integral: that of
`a (x² - e²) + b` over e. -/
theorem walk_le {f : ℕ → ℕ} {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hf : ∀ r : ℕ, (r : ℝ) ≤ x ^ 2 → (f r : ℝ) ≤ a * r + b) (l : ℕ) :
    ∀ c : ℕ, (l : ℝ) + c ^ 2 = x ^ 2 →
      (walk f l c : ℝ) ≤ a * (l + 2 / 3 * x ^ 3 - x ^ 2 * c + c ^ 3 / 3) + b * (x - c + 1) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro c hl
    have h1 := hf l (by nlinarith [sq_nonneg (c : ℝ)])
    have hc : (0 : ℝ) ≤ c := c.cast_nonneg
    have hcx : (c : ℝ) ≤ x := abs_le_of_sq_le_sq' (by nlinarith [l.cast_nonneg (α := ℝ)]) hx |>.2
    rw [walk]
    split_ifs with h
    · have hl' : ((l - (2 * c + 1) : ℕ) : ℝ) = l - (2 * c + 1) := by
        rw [Nat.cast_sub h]; push_cast; ring
      have h2 := ih (l - (2 * c + 1)) (by omega) (c + 1) (by rw [hl']; push_cast; linarith)
      rw [hl'] at h2
      push_cast at h2 ⊢
      rw [← hl] at h2 ⊢
      nlinarith [mul_nonneg ha hc]
    · push_cast
      have h2 : 0 ≤ a * ((x - c) ^ 2 * (2 * x + c) / 3) := by positivity
      have h3 : 0 ≤ b * (x - c) := mul_nonneg hb (by linarith)
      nlinarith

/-- The same from the first square on. -/
theorem walk_all_le {f : ℕ → ℕ} {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ r : ℕ, r ≤ n → (f r : ℝ) ≤ a * r + b) :
    (walk f n 0 : ℝ) ≤ a * (√n ^ 2 + 2 / 3 * √n ^ 3) + b * (√n + 1) := by
  have hn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have := walk_le ha hb (Real.sqrt_nonneg n)
    (fun r hr => hf r (by rw [hn] at hr; exact_mod_cast hr)) n 0 (by simp [hn])
  simpa [hn] using this

theorem costOne_le (N r : ℕ) : (costOne N r : ℝ) ≤ outer N + inner N * (√r + 1) := by
  have := walk_all_le (f := fun _ => inner N) (a := 0) (b := inner N) r le_rfl (Nat.cast_nonneg _)
    (by simp)
  simp only [costOne]; push_cast; linarith

/-- The root is below the line that touches it at 0.64 r. -/
theorem costTwo_le (N r : ℕ) : (costTwo N r : ℝ) ≤
    inner N * (49 / 60 * √r ^ 2 + 81 / 40 * √r + 1) + outer N * (√r + 2) := by
  have hA : (0 : ℝ) ≤ inner N := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ outer N := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [costTwo, walk]; simp [costOne, walk]; linarith
  · have hy : (0 : ℝ) < √r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
    generalize hyy : √(r : ℝ) = y at hy ⊢
    have := walk_all_le (f := costOne N) (a := 5 * inner N / (8 * y))
      (b := outer N + inner N + 2 / 5 * inner N * y) r (by positivity) (by positivity) (by
        intro s _
        refine le_trans (costOne_le N s) ?_
        have hs : √(s : ℝ) ^ 2 = s := Real.sq_sqrt s.cast_nonneg
        have h1 : √(s : ℝ) ≤ 5 / (8 * y) * s + 2 / 5 * y := by
          generalize √(s : ℝ) = z at hs
          rw [← hs, ← sub_nonneg]
          have : 5 / (8 * y) * z ^ 2 + 2 / 5 * y - z = 5 * (z - 4 / 5 * y) ^ 2 / (8 * y) := by
            field_simp; ring
          rw [this]; positivity
        have := mul_le_mul_of_nonneg_left h1 hA
        calc _ ≤ outer N + inner N * (5 / (8 * y) * s + 2 / 5 * y) + (inner N : ℝ) := by linarith
          _ = _ := by ring)
    rw [hyy] at this
    have e : 5 * (inner N : ℝ) / (8 * y) * (y ^ 2 + 2 / 3 * y ^ 3) =
        inner N * (5 / 8 * y + 5 / 12 * y ^ 2) := by field_simp; ring
    rw [e] at this
    simp only [costTwo]; push_cast; nlinarith

/-- What the whole program costs, in powers of the root of n. -/
theorem walk_two_le (n : ℕ) : (walk (costTwo n) n 0 : ℝ) ≤
    inner n * (49 / 90 * √n ^ 3 + 341 / 120 * √n ^ 2 + 121 / 40 * √n + 1) +
      outer n * (√n + 1) * (√n + 2) := by
  have hA : (0 : ℝ) ≤ inner n := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ outer n := Nat.cast_nonneg _
  have := walk_all_le (f := costTwo n) (a := 49 / 60 * inner n)
    (b := inner n * (81 / 40 * √n + 1) + outer n * (√n + 2)) n (by positivity) (by positivity) (by
      intro r hr
      have h1 : √(r : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hr)
      have hr : √(r : ℝ) ^ 2 = r := Real.sq_sqrt r.cast_nonneg
      calc _ ≤ _ := costTwo_le n r
        _ ≤ inner n * (49 / 60 * √r ^ 2 + 81 / 40 * √n + 1) + outer n * (√n + 2) := by gcongr
        _ = _ := by rw [hr]; ring)
  refine le_trans this (le_of_eq ?_)
  ring

/-- 16,200,000 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) : 16200000 * (walk (costTwo n) n 0 + 6) ≤
    Lists.logsAt [[1109700000, 2483460000000, 1225], [89100000, 297950400000, 147]] n
      (1 * n + 0).log2 := by
  have h1 := walk_two_le n
  have hn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  have hx := Real.sqrt_nonneg (n : ℝ)
  have hx1 : √(n : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hi : (inner n : ℝ) ≤ (25 + 3 * n.log2) / 2 := by
    have : 2 * inner n ≤ 25 + 3 * n.log2 := by unfold inner; omega
    have : (2 : ℝ) * inner n ≤ 25 + 3 * n.log2 := by exact_mod_cast this
    linarith
  have ho : (outer n : ℝ) = 25 + 2 * n.log2 := by unfold outer; push_cast; ring
  have h3 : √(n : ℝ) ^ 3 ≤ n * (n + 45000 ^ 2) / 90000 := by
    have : √(n : ℝ) ≤ (n + 45000 ^ 2) / 90000 := by nlinarith [sq_nonneg (√(n : ℝ) - 45000)]
    calc √(n : ℝ) ^ 3 = n * √n := by rw [pow_succ, hn]
      _ ≤ n * ((n + 45000 ^ 2) / 90000) := by gcongr
      _ = _ := by ring
  have h4 : (walk (costTwo n) n 0 : ℝ) ≤
      (25 + 3 * n.log2) / 2 * (49 / 90 * (n * (n + 45000 ^ 2) / 90000) + 6 * n + 1) +
        (25 + 2 * n.log2) * (4 * n + 2) := by
    refine le_trans h1 (add_le_add ?_ ?_)
    · refine mul_le_mul hi ?_ (by positivity) (by positivity)
      rw [hn]; linarith
    · rw [ho, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
  have h5 : (16200000 * (walk (costTwo n) n 0 + 6) : ℝ) ≤
      1109700000 + n * (2483460000000 + n * 1225) +
        n.log2 * (89100000 + n * (297950400000 + n * 147)) := by
    linarith
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, zero_mul]
  exact_mod_cast h5

/-- The program takes at most 1,443,220,567,657,460 steps on average. -/
theorem certificate : Certified problem program 1443220567657460 1 :=
  sizedBy.certify_logs 16200000 [[1109700000, 2483460000000, 1225], [89100000, 297950400000, 147]]
    1 0 31 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left _ h2) (bound x)⟩)
    (by decide +kernel)

end Submission
