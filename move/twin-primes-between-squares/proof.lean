import BetterBound.Problems.TwinPrimes
import BetterBound.Certify
import BetterBound.Library.Divides

/-! # The starting program for `twin-primes-between-squares`

It tests every number x between the two squares, one after another, and remembers whether the
two numbers before x were prime. A number between n · n and (n + 1) · (n + 1) is prime if none
of 2, 3, …, n divides it.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.TwinPrimes

namespace Submission

open Divides

def program : Program := scheme_file! "program.scm"

/-! ## Primes between the squares -/

theorem succ_sq (n : Nat) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
  rw [Nat.add_mul, Nat.mul_add]; omega

/-- Between the two squares, a number is prime if none of 2, …, n divides it. -/
theorem prime_iff {n x : Nat} (h1 : n * n < x) (h2 : x < (n + 1) * (n + 1)) :
    TwinPrimes.Prime x ↔ ∀ e, 2 ≤ e → e ≤ n → ¬ e ∣ x := by
  have hn : 1 ≤ n := by rcases n with _ | n <;> omega
  have hx : n < x := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n hn) h1
  constructor
  · rintro ⟨-, h⟩ e he1 he2 h0
    rcases h e h0 with h | h <;> omega
  · intro h
    refine ⟨by omega, fun d ⟨e, he⟩ => ?_⟩
    have d0 : d ≠ 0 := by rintro rfl; omega
    have e0 : e ≠ 0 := by rintro rfl; omega
    rcases Nat.lt_or_ge n d with hd | hd
    · rcases Nat.lt_or_ge n e with he' | he'
      · have := Nat.mul_le_mul hd he'; simp only [Nat.succ_eq_add_one] at this; omega
      · rcases Nat.lt_or_ge e 2 with h3 | h3
        · right; rw [he, show e = 1 by omega, Nat.mul_one]
        · exact absurd ⟨d, by rw [he, Nat.mul_comm]⟩ (h e h3 he')
    · rcases Nat.lt_or_ge d 2 with h3 | h3
      · left; omega
      · exact absurd ⟨e, he⟩ (h d h3 hd)

/-- Twin primes after `s`, the larger of them at most `x`. -/
def Seen (s x : Nat) : Prop := ∃ p, s < p ∧ p + 2 ≤ x ∧ TwinPrimes.Prime p ∧ TwinPrimes.Prime (p + 2)

theorem seen_succ {s x : Nat} :
    Seen s (x + 1) ↔ Seen s x ∨ (TwinPrimes.Prime (x + 1) ∧ s < x - 1 ∧ TwinPrimes.Prime (x - 1)) := by
  constructor
  · rintro ⟨p, h1, h2, h3, h4⟩
    by_cases h : p + 2 ≤ x
    · exact .inl ⟨p, h1, h, h3, h4⟩
    · obtain rfl : x = p + 1 := by omega
      exact .inr ⟨h4, h1, h3⟩
  · rintro (⟨p, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨p, h1, by omega, h3, h4⟩
    · exact ⟨x - 1, h2, by omega, h3, by rwa [show x - 1 + 2 = x + 1 by omega]⟩

/-! ## The program does that -/

/-- What a number d costs in `prime?`, beside the rounds of `divides?`. -/
def perDivisor (n : Nat) : Nat := 24 + 3 * n.log2

theorem prime_spec (x n k : Nat) : ∀ d p t, d + k = n + 1 → 1 ≤ d →
    Calls program 1 [.int x, .int d, .int n, .bool p] ⟨[], t⟩ fun v s =>
      (∃ b, v = .bool b ∧ (b = true ↔ p = true ∧ ∀ e, d ≤ e → e ≤ n → ¬ e ∣ x)) ∧
        s.heap = [] ∧
        s.steps ≤ t + (tries (10 + x.log2) x d k + (k * perDivisor n + (n.log2 + 6))) := by
  induction k with
  | zero =>
    intro d p t hk hd
    have h1 : shorter n d ≤ n.log2 := shorter_log (by omega)
    enter
    rw [ite_eq_left (by omega)]
    exact ⟨⟨fun h => ⟨h, fun e _ _ => by omega⟩, fun h => h.1⟩, by omega⟩
  | succ k ih =>
    intro d p t hk hd
    have h1 : shorter n d ≤ n.log2 := shorter_log (by omega)
    have h2 : longest d 1 (d + 1 : Nat) ≤ n.log2 + 1 := by
      have := Nat.lt_log2_self (n := n)
      have : 2 ^ (n.log2 + 1 + 1) = 2 ^ (n.log2 + 1) * 2 := Nat.pow_succ ..
      exact longest_le (by omega) (by omega) (by omega)
    have h3 : d.log2 ≤ n.log2 := log2_mono (by omega)
    have h4 : (k + 1) * perDivisor n = k * perDivisor n + (24 + 3 * n.log2) := Nat.succ_mul ..
    enter
    rw [ite_eq_right (by omega)]
    refine (divides_spec (p := program) rfl hd [] x _ (Nat.le_refl x)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h5⟩
    simp only at h5
    step
    have next (q : Bool) (t' : Nat) (hq : q = true ↔ p = true ∧ ¬ d ∣ x)
        (ht : t' ≤ t + x / d * (10 + x.log2 + d.log2) + (24 + 3 * n.log2)) :
        Calls program 1 [.int x, .int (d + 1 : Nat), .int n, .bool q] ⟨[], t'⟩ fun v s =>
          (∃ b, v = .bool b ∧ (b = true ↔ p = true ∧ ∀ e, d ≤ e → e ≤ n → ¬ e ∣ x)) ∧
            s.heap = [] ∧ s.steps ≤
              t + (tries (10 + x.log2) x d (k + 1) + ((k + 1) * perDivisor n + (n.log2 + 6))) := by
      refine (ih (d + 1) q t' (by omega) (by omega)).mono
        fun v s ⟨⟨b, h6, h7⟩, h8, h9⟩ => ⟨⟨b, h6, ?_⟩, h8, by rw [tries]; omega⟩
      rw [h7, hq, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨h, h'⟩ e he => ?_, fun h =>
        ⟨h d (Nat.le_refl d) (by omega), fun e he => h e (by omega)⟩⟩
      rcases Nat.lt_or_eq_of_le he with he | rfl
      · exact h' e he
      · exact fun _ => h
    split
    · next h => exact next false _ (by simp [h]) (by omega)
    · next h => exact next p _ (by simp [h]) (by omega)

theorem multiply_spec (n b : Nat) : ∀ c t, c + n * b ≤ n * n → b ≤ n →
    Calls program 2 [.int n, .int b, .int c] ⟨[], t⟩ fun v s =>
      v = .int (c + n * b : Nat) ∧ s.heap = [] ∧ s.steps ≤ t + (b * (13 + 3 * n.log2) + 5) := by
  induction b with
  | zero => intro c t _ _; enter; simp
  | succ b ih =>
    intro c t hc hb
    rw [Nat.mul_succ] at hc
    have h1 : longest (b + 1 : Nat) 1 b ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest c n (c + n : Nat) ≤ (n * n).log2 := longest_log (by omega) (by omega) (by omega)
    have h3 := log2_mul_le n n
    have h4 : (b + 1) * (13 + 3 * n.log2) = b * (13 + 3 * n.log2) + (13 + 3 * n.log2) :=
      Nat.succ_mul ..
    enter
    exact (ih (c + n) _ (by omega) (by omega)).mono fun v s ⟨h5, h6, h7⟩ =>
      ⟨by rw [h5, Nat.mul_succ]; congr 2; omega, h6, by omega⟩

/-- What one number between the squares costs. -/
def perNumber (n : Nat) : Nat :=
  tries (11 + 2 * n.log2) (n * n + 2 * n) 2 (n - 1) + n * perDivisor n + 4 * n.log2 + 30

/-- `look` with `k` numbers left to test after `x`. -/
theorem look_spec (n k : Nat) : ∀ x b e f t, n * n ≤ x → x + k = n * n + 2 * n →
    (b = true ↔ n * n < x ∧ TwinPrimes.Prime x) → (e = true ↔ n * n < x - 1 ∧ TwinPrimes.Prime (x - 1)) →
    (f = true ↔ Seen (n * n) x) →
    Calls program 3 [.int (x + 1 : Nat), .int k, .int n, .bool b, .bool e, .bool f] ⟨[], t⟩
      fun v s => (∃ a, v = .bool a ∧ (a = true ↔ Seen (n * n) (n * n + 2 * n))) ∧
        s.steps ≤ t + (k * perNumber n + 5) := by
  induction k with
  | zero =>
    intro x b e f t _ hk _ _ hf
    obtain rfl : x = n * n + 2 * n := by omega
    enter
    exact ⟨hf, by omega⟩
  | succ k ih =>
    intro x b e f t hx hk hb he hf
    have hn : 1 ≤ n := by rcases n with _ | n <;> omega
    have sq := succ_sq n
    have h0 := Nat.lt_log2_self (n := n)
    have hm : (n + 1) * (n + 1) ≤ 2 ^ (2 * n.log2 + 2) := by
      rw [show 2 * n.log2 + 2 = (n.log2 + 1) + (n.log2 + 1) by omega, Nat.pow_add]
      exact Nat.mul_le_mul h0 h0
    have hp' : 2 ^ (2 * n.log2 + 3) = 2 ^ (2 * n.log2 + 2) * 2 := Nat.pow_succ ..
    have hp1 : 2 ^ (n.log2 + 2) = 2 ^ (n.log2 + 1) * 2 := Nat.pow_succ ..
    have h1 : longest (x + 1 : Nat) 1 (x + 2 : Nat) ≤ 2 * n.log2 + 2 :=
      longest_le (by omega) (by omega) (by omega)
    have h2 : longest (k + 1 : Nat) 1 k ≤ n.log2 + 1 :=
      longest_le (by omega) (by omega) (by omega)
    have h3 : (x + 1).log2 ≤ 2 * n.log2 + 1 :=
      Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr
        (show x + 1 < 2 ^ (2 * n.log2 + 2) by omega))
    have h4 := tries_le_tries (show 10 + (x + 1).log2 ≤ 11 + 2 * n.log2 by omega)
      (show x + 1 ≤ n * n + 2 * n by omega) 2 (n - 1)
    have h5 : (n - 1) * perDivisor n ≤ n * perDivisor n := Nat.mul_le_mul_right _ (by omega)
    have h6 : (k + 1) * perNumber n = k * perNumber n + (tries (11 + 2 * n.log2) (n * n + 2 * n) 2
      (n - 1) + n * perDivisor n + 4 * n.log2 + 30) := Nat.succ_mul ..
    enter
    refine (prime_spec (x + 1) n (n - 1) 2 true _ (by omega) (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨⟨p, rfl, h7⟩, rfl, h8⟩
    simp only [true_and] at h7 h8
    rw [← prime_iff (by omega) (by omega)] at h7
    have next (g : Bool) (t' : Nat) (hg : g = true ↔ f = true ∨ (p = true ∧ e = true))
        (ht : t' ≤ t + perNumber n) :
        Calls program 3 [.int (x + 2 : Nat), .int k, .int n, .bool p, .bool b, .bool g] ⟨[], t'⟩
          fun v s => (∃ a, v = .bool a ∧ (a = true ↔ Seen (n * n) (n * n + 2 * n))) ∧
            s.steps ≤ t + ((k + 1) * perNumber n + 5) :=
      (ih (x + 1) p b g t' (by omega) (by omega) (h7.trans ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩)
        hb (by rw [hg, seen_succ, hf, h7, he])).mono fun v s ⟨h9, h10⟩ => ⟨h9, by
          rw [show perNumber n = tries (11 + 2 * n.log2) (n * n + 2 * n) 2 (n - 1) +
            n * perDivisor n + 4 * n.log2 + 30 from rfl] at ht; omega⟩
    step
    split
    · next h9 => exact next f _ (by simp [h9]) (by unfold perNumber; omega)
    · split
      · next h9 => exact next f _ (by simp [h9]) (by unfold perNumber; omega)
      · next h9 h10 =>
        exact next true _ (by simp at h9 h10; simp [h9, h10]) (by unfold perNumber; omega)

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) : program.Answers (args n) fun d t => Correct n d ∧
    t ≤ 2 * n * perNumber n + n * (13 + 3 * n.log2) + 3 * n.log2 + 40 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (multiply_spec n n 0 _ (by omega) (Nat.le_refl n)).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
  have h2 : longest (n * n : Nat) 1 (n * n + 1 : Nat) ≤ 2 * n.log2 + 2 := by
    have h0 := Nat.lt_log2_self (n := n)
    have hm : (n + 1) * (n + 1) ≤ 2 ^ (2 * n.log2 + 2) := by
      rw [show 2 * n.log2 + 2 = (n.log2 + 1) + (n.log2 + 1) by omega, Nat.pow_add]
      exact Nat.mul_le_mul h0 h0
    rw [succ_sq] at hm
    have hp : 2 ^ (2 * n.log2 + 3) = 2 ^ (2 * n.log2 + 2) * 2 := Nat.pow_succ ..
    have := Nat.two_pow_pos (2 * n.log2 + 2)
    exact longest_le (by omega) (by omega) (by omega)
  have h3 : longest n n (n + n : Nat) ≤ n.log2 + 1 := by
    have h0 := Nat.lt_log2_self (n := n)
    have hp : 2 ^ (n.log2 + 2) = 2 ^ (n.log2 + 1) * 2 := Nat.pow_succ ..
    exact longest_le (by omega) (by omega) (by omega)
  have none : ¬ Seen (n * n) (n * n) := by rintro ⟨p, h1, h2, -⟩; omega
  simp only at h1
  step
  refine (look_spec n (n + n) (n * n) false false false _ (Nat.le_refl _) (by omega) (by simp)
    (by simp <;> omega) (by simp [none])).mono ?_
  rintro v s ⟨⟨a, rfl, h4⟩, h5⟩
  refine ⟨.bool a, rfl, Data.says_bool (h4.trans ?_), by rw [Nat.two_mul]; omega⟩
  have sq := succ_sq n
  constructor <;> rintro ⟨p, p1, p2, p3⟩ <;> exact ⟨p, p1, by omega, p3⟩

open Divides

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id (α := ℕ)

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-- 100 times the program's bound, as polynomials in n and the logarithm of n. -/
theorem bound (n : ℕ) :
    100 * (2 * n * perNumber n + n * (13 + 3 * n.log2) + 3 * n.log2 + 40) ≤
      Lists.logsAt [[4000, 7300, 5160, 180], [300, 1100, 4156, 1778], [0, 0, 760, 380]] n
        (1 * n + 0).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, zero_add, mul_zero]
  rcases n with _ | m
  · simp
  have h1 := tries_all (11 + 2 * (m + 1).log2) ((m + 1) * (m + 1) + 2 * (m + 1)) (m + 1).log2
  have h2 := tries_mono (11 + 2 * (m + 1).log2) ((m + 1) * (m + 1) + 2 * (m + 1)) 1 (j := m + 1)
    (k := 2 ^ ((m + 1).log2 + 1) - 1) (by have := Nat.lt_log2_self (n := m + 1); omega)
  rw [tries, show Nat.log2 1 = 0 by decide, Nat.div_one] at h2
  simp only [perNumber, perDivisor, Nat.add_sub_cancel]
  generalize (m + 1).log2 = l at *
  generalize tries (11 + 2 * l) ((m + 1) * (m + 1) + 2 * (m + 1)) (1 + 1) m = a at *
  generalize tries (11 + 2 * l) ((m + 1) * (m + 1) + 2 * (m + 1)) 1 (2 ^ (l + 1) - 1) = b at *
  generalize m + 1 = n at *
  have h3 : 200 * a ≤ (n * n + 2 * n) * (380 * l ^ 2 + 1778 * l + 180) := by linarith
  have := Nat.mul_le_mul_left n h3
  linarith

/-- The program takes at most 26,576,884,887,180,322,482,023,131,034,105 steps on
average. -/
theorem certificate : Certified problem program 26576884887180322482023131034105 1 :=
  sizedBy.certify_logs 100 [[4000, 7300, 5160, 180], [300, 1100, 4156, 1778], [0, 0, 760, 380]]
    1 0 31 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left _ h2) (bound x)⟩)
    (by decide +kernel)

end Submission
