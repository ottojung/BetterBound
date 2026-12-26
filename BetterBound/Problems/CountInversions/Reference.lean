import BetterBound.Problems.Pairs
import BetterBound.Reader
import BetterBound.Problems.CountInversions.Task

/-!
# The reference program for `count-inversions`

It compares every number with every later one. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.CountInversions

/-- The reference program. -/
def reference : Program := scheme! "
; count, and how many of the numbers from place i on are smaller than n
(define (smaller n xs i count)
  (if (= i (vector-length xs))
      count
      (smaller n xs (+ i 1)
        (if (< (vector-ref xs i) n)
            (+ count 1)
            count))))

; go through the numbers from place i on and count the smaller ones after each
(define (scan xs i count)
  (if (= i (vector-length xs))
      count
      (scan xs (+ i 1)
        (+ count (smaller (vector-ref xs i) xs (+ i 1) 0)))))

(define (count-inversions xs)
  (scan xs 0 0))"

/-- What comparing two numbers costs in a list of `n` numbers: 35 steps, 7 of them for numbers
below 256, and three operations on numbers up to `n`. -/
def pair (n : Nat) : Nat := 35 + 3 * n.log2

theorem smaller_spec (n : Nat) (hn : n < 256) (x : List Nat) (k i count t : Nat)
    (hk : i + k = x.length) (hcount : count ≤ i) :
    Calls reference 0 [.int n, .vec 0, .int i, .int count] ⟨[x.map fun n : Nat => .int n], t⟩
      fun v s => v = .int (count + smaller n (x.drop i) : Nat) ∧
        s.heap = [x.map fun n : Nat => .int n] ∧
        s.steps ≤ t + k * pair x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i count t with
  | zero =>
    enter
    simp [show i = x.length by omega, smaller] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest count 1 (count + 1 : Nat) ≤ x.length.log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : shorter x[i] n ≤ 7 := shorter_le (by omega)
    have hr : (k + 1) * pair x.length = k * pair x.length + (35 + 3 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h =>
      refine (ih (i + 1) _ _ (by omega) (by omega) (shorter_log (by omega))).mono
        fun v s ⟨h1, h2, h3⟩ => ⟨?_, h2, by omega⟩
      rw [h1, smaller, smaller, List.countP_cons_of_pos (by simpa using h)]; congr 2; omega
    · next h =>
      refine (ih (i + 1) _ _ (by omega) (by omega) (shorter_log (by omega))).mono
        fun v s ⟨h1, h2, h3⟩ => ⟨?_, h2, by omega⟩
      rw [h1, smaller, smaller, List.countP_cons_of_neg (by simpa using h)]

/-- What each number costs beside its pairs, twice over. -/
def extra (n : Nat) : Nat := 29 + 9 * n.log2

/-- The bound is stated twice over, because the pairs are half of the square. -/
theorem scan (x : List Nat) (hx : ∀ a ∈ x, a < 256) (k i count t : Nat) (hk : i + k = x.length)
    (hcount : count ≤ i * x.length) :
    Calls reference 1 [.vec 0, .int i, .int count] ⟨[x.map fun n : Nat => .int n], t⟩ fun v s =>
      v = .int (count + inversions (x.drop i) : Nat) ∧
        2 * s.steps ≤ 2 * t + k * k * pair x.length + k * extra x.length + 2 * x.length.log2 + 16 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i count t with
  | zero =>
    enter
    simp [show i = x.length by omega, inversions] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hs : smaller x[i] (x.drop (i + 1)) ≤ x.length :=
      Nat.le_trans List.countP_le_length (by simp)
    have hm : i * x.length + x.length = (i + 1) * x.length := (Nat.succ_mul ..).symm
    have hm' : (i + 1) * x.length ≤ x.length * x.length := Nat.mul_le_mul_right _ hi
    have h2 : longest count (smaller x[i] (x.drop (i + 1)))
        (count + smaller x[i] (x.drop (i + 1)) : Nat) ≤ 2 * x.length.log2 + 1 := by
      have := log2_mul_le x.length x.length
      exact Nat.le_trans (longest_log (n := x.length * x.length) (by omega) (by omega) (by omega))
        (by omega)
    have hp : pair x.length = 35 + 3 * x.length.log2 := rfl
    have hr : (k + 1) * extra x.length = k * extra x.length + (29 + 9 * x.length.log2) :=
      Nat.succ_mul ..
    have hq := square_succ k (pair x.length)
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi, inversions]
    refine (smaller_spec x[i] (hx _ (List.getElem_mem hi)) x k (i + 1) 0 _ (by omega) (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h3⟩
    simp only at h3
    step
    exact (ih (i + 1) _ _ (by omega) (by omega) (shorter_log (by omega))).mono fun v s ⟨h4, h5⟩ =>
      ⟨by rw [h4, Nat.add_assoc], by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Nat) (hx : ∀ a ∈ x, a < 256) : reference.Answers (args x) fun d n =>
    Correct x d ∧ 2 * n ≤
      x.length * x.length * pair x.length + x.length * extra x.length + 2 * x.length.log2 + 18 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  exact (scan x hx x.length 0 0 _ (by omega) (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int (inversions x), by rw [h1]; simp [Shows], rfl, by omega⟩

end BetterBound.Problems.CountInversions
