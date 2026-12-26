import BetterBound.Reader

/-!
# Does one number divide another?

`abundant-number` and `twin-primes-between-squares` start with the same procedure, which takes
one number away from the other until too little is left. Here is what it does, and what it costs
to try many numbers with it. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Divides

/-- The procedure. -/
def divides : Program := scheme! "
; does d divide n? Take d away until less than d is left
(define (divides? d n)
  (if (< n d)
      (= n 0)
      (divides? d (- n d))))"

/-- What it costs to find out whether `d` divides `m`, if `m` is at most `n`. -/
theorem divides_spec {p : Program} (hp : p[0]? = divides[0]?) {n d : Nat} (hd : 0 < d) (h : Heap)
    (m : Nat) : ∀ t, m ≤ n → Calls p 0 [.int d, .int m] ⟨h, t⟩ fun v s =>
      v = .bool (d ∣ m) ∧ s.heap = h ∧
        s.steps ≤ t + m / d * (10 + n.log2 + d.log2) + 7 + d.log2 := by
  rw [Nat.add_assoc 10]
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t hm
    have h1 : shorter m d ≤ d.log2 := shorter_log (by omega)
    refine Calls.intro (hp.trans rfl) rfl ?_
    step
    split
    · next hlt =>
      have hdvd : d ∣ m ↔ m = 0 :=
        ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (by omega), fun h => h ▸ Nat.dvd_zero d⟩
      simp only [hdvd, true_and]
      omega
    · next hlt =>
      have h2 : longest m d (m - d) ≤ n.log2 := longest_log (by omega) (by omega) (by omega)
      have hdiv : m / d = (m - d) / d + 1 := Nat.div_eq_sub_div hd (by omega)
      have hdvd : d ∣ m ↔ d ∣ m - d := (Nat.dvd_sub_iff_left (by omega) (Nat.dvd_refl d)).symm
      rw [show (m : Int) - d = (m - d : Nat) by omega] at h2 ⊢
      rw [hdiv, Nat.succ_mul]
      simp only [hdvd]
      exact (ih (m - d) (by omega) _ (by omega)).mono fun v s ⟨h3, h4, h5⟩ => ⟨h3, h4, by omega⟩

/-- The numbers of rounds times `c + d.log2`, added up for the `k` numbers d from `d` on. -/
def tries (c n d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n / d * (c + d.log2) + tries c n (d + 1) k

theorem tries_add (c n d j k : Nat) : tries c n d (j + k) = tries c n d j + tries c n (d + j) k := by
  induction j generalizing d with
  | zero => simp [tries]
  | succ j ih =>
    rw [show j + 1 + k = j + k + 1 by omega, tries, tries, ih,
      show d + 1 + j = d + (j + 1) by omega, Nat.add_assoc]

theorem tries_mono (c n d : Nat) {j k : Nat} (h : j ≤ k) : tries c n d j ≤ tries c n d k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tries_add]; exact Nat.le_add_right _ _

theorem tries_le_tries {c c' n n' : Nat} (hc : c ≤ c') (hn : n ≤ n') (d k : Nat) :
    tries c n d k ≤ tries c' n' d k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.div_le_div_right hn) (by omega)) (ih (d + 1))

/-- The numbers of rounds alone. -/
def rounds (n d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n / d + rounds n (d + 1) k

/-- Twice as many numbers, each twice as large, take no more rounds. -/
theorem rounds_double (n d k : Nat) (hd : 0 < d) : rounds n (2 * d) (2 * k) ≤ rounds n d k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 : n / (2 * d) * 2 ≤ n / d := by
      rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ _
    have h2 : n / (2 * d + 1) ≤ n / (2 * d) := Nat.div_le_div_left (by omega) (by omega)
    have := ih (d + 1) (by omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, rounds, rounds, rounds,
      show 2 * d + 1 + 1 = 2 * (d + 1) by omega]
    omega

/-- All numbers with `i + 3` binary digits together take at most 0.76 n rounds. -/
theorem rounds_block (n i : Nat) : 100 * rounds n (2 ^ (i + 2)) (2 ^ (i + 2)) ≤ 76 * n := by
  induction i with
  | zero => simp [rounds]; omega
  | succ i ih =>
    have := rounds_double n (2 ^ (i + 2)) (2 ^ (i + 2)) (Nat.two_pow_pos _)
    rw [show i + 1 + 2 = i + 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2]; omega

theorem tries_le (c n i k d : Nat) (h : d + k ≤ 2 ^ (i + 1)) (hd : 0 < d) :
    tries c n d k ≤ rounds n d k * (c + i) := by
  induction k generalizing d with
  | zero => simp [tries]
  | succ k ih =>
    have h1 : d.log2 ≤ i := Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (by omega))
    have := Nat.mul_le_mul_left (n / d) (show c + d.log2 ≤ c + i by omega)
    have := ih (d + 1) (by omega) (by omega)
    rw [tries, rounds, Nat.add_mul]; omega

/-- Trying all numbers below `2 ^ (i + 1)`. -/
theorem tries_all (c n i : Nat) : 200 * tries c n 1 (2 ^ (i + 1) - 1) ≤
    n * (152 * ((i + 1) * c) + 76 * (i * (i + 1)) + 63 * c + 15) := by
  induction i with
  | zero => simp [tries]; rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left n (by omega)
  | succ i ih =>
    match i with
    | 0 =>
      have h1 := Nat.mul_le_mul_right (c + 1) (show 200 * (n / 2 + n / 3) ≤ n * 167 by omega)
      rw [Nat.mul_assoc n] at h1
      simp [tries, show Nat.log2 2 = 1 by decide, show Nat.log2 3 = 1 by decide]
      rw [← Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 200 (_ + _), Nat.mul_left_comm]
      refine Nat.le_trans (Nat.add_le_add_left h1 _) ?_
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
    | i + 1 =>
      have hp := Nat.two_pow_pos (i + 2)
      have h1 := tries_le c n (i + 2) (2 ^ (i + 2)) (2 ^ (i + 2))
        (by rw [Nat.pow_succ _ (i + 2)]; omega) hp
      have h2 := Nat.mul_le_mul_right (c + (i + 2)) (rounds_block n i)
      have h3 : 200 * tries c n (2 ^ (i + 2)) (2 ^ (i + 2)) ≤ n * (152 * (c + (i + 2))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm n] at h2 ⊢; omega
      show 200 * tries c n 1 (2 ^ (i + 2 + 1) - 1) ≤ _
      rw [show 2 ^ (i + 2 + 1) - 1 = (2 ^ (i + 2) - 1) + 2 ^ (i + 2) by rw [Nat.pow_succ]; omega,
        tries_add, show 1 + (2 ^ (i + 2) - 1) = 2 ^ (i + 2) by omega, Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add ih h3) ?_
      rw [← Nat.mul_add]
      refine Nat.mul_le_mul_left n ?_
      simp only [Nat.add_mul, Nat.mul_add]; omega

end BetterBound.Problems.Divides
