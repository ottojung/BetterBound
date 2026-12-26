import BetterBound.Problems.Pairs
import BetterBound.Reader
import BetterBound.Problems.RepeatedNumber.Task

/-!
# The reference program for `repeated-number` and `repeated-number-in-place`

It compares every number with every later one, and stops at the first two that are equal. It
makes no vector, as `repeated-number-in-place` asks. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.RepeatedNumber

/-- The reference program. -/
def reference : Program := scheme! "
; is n at place i or at one after it?
(define (later? n xs i)
  (if (= i (vector-length xs))
      #f
      (if (= n (vector-ref xs i))
          #t
          (later? n xs (+ i 1)))))

; is a number from place i on there again later?
(define (scan xs i)
  (if (= i (vector-length xs))
      #f
      (if (later? (vector-ref xs i) xs (+ i 1))
          #t
          (scan xs (+ i 1)))))

(define (repeated-number xs)
  (scan xs 0))"

theorem repeated_cons (n : Nat) (x : List Nat) : Repeated (n :: x) ↔ n ∈ x ∨ Repeated x := by
  constructor
  · rintro ⟨m, a, b, c, h⟩
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact .inl (by rw [h.1, h.2]; simp)
    | cons _ a =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact .inr ⟨m, a, b, c, by simpa using h.2⟩
  · rintro (h | ⟨m, a, b, c, h⟩)
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem h
      exact ⟨n, [], b, c, rfl⟩
    · exact ⟨m, n :: a, b, c, by rw [h]; rfl⟩

theorem not_repeated_nil : ¬ Repeated [] := by rintro ⟨n, a, b, c, h⟩; simp at h

/-- What comparing two numbers costs in a list of `n` numbers: 35 steps, 15 of them for
numbers below 65,536, and two operations on numbers up to `n`. -/
def pair (n : Nat) : Nat := 35 + 2 * n.log2

theorem later_spec (n : Nat) (hn : n < 65536) (x : List Nat) (k i t : Nat) (hk : i + k = x.length) :
    Calls reference 0 [.int n, .vec 0, .int i] ⟨[x.map fun n : Nat => .int n], t⟩ fun v s =>
      v = .bool ((x.drop i).contains n) ∧ s.heap = [x.map fun n : Nat => .int n] ∧
        s.steps ≤ t + k * pair x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : shorter n x[i] ≤ 15 := shorter_le (by omega)
    have hr : (k + 1) * pair x.length = k * pair x.length + (35 + 2 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h => exact ⟨by rw [List.contains_cons, beq_iff_eq.mpr h, Bool.true_or], by omega⟩
    · next h =>
      exact (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v s ⟨h1, h2, h3⟩ =>
        ⟨by rw [h1, List.contains_cons, beq_eq_false_iff_ne.mpr h, Bool.false_or], h2, by omega⟩

/-- What each number costs beside its pairs, twice over. -/
def extra (n : Nat) : Nat := 23 + 6 * n.log2

/-- The bound is stated twice over, because the pairs are half of the square. -/
theorem scan (x : List Nat) (hx : ∀ a ∈ x, a < 65536) (k i t : Nat) (hk : i + k = x.length) :
    Calls reference 1 [.vec 0, .int i] ⟨[x.map fun n : Nat => .int n], t⟩ fun v s =>
      ∃ b, v = .bool b ∧ (b = true ↔ Repeated (x.drop i)) ∧
        2 * s.steps ≤ 2 * t + k * k * pair x.length + k * extra x.length + 2 * x.length.log2 + 16 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega, not_repeated_nil] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hp : pair x.length = 35 + 2 * x.length.log2 := rfl
    have hr : (k + 1) * extra x.length = k * extra x.length + (23 + 6 * x.length.log2) :=
      Nat.succ_mul ..
    have hq := square_succ k (pair x.length)
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi, repeated_cons]
    refine (later_spec x[i] (hx _ (List.getElem_mem hi)) x k (i + 1) _ (by omega)).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
    simp only at h2
    step
    split
    · next h =>
      refine (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v s ⟨b, h3, h4, h5⟩ =>
        ⟨b, h3, by rw [h4]; simp_all, by omega⟩
    · next h => exact ⟨by simp_all, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Nat) (hx : ∀ a ∈ x, a < 65536) : reference.Answers (args x) fun d n =>
    Correct x d ∧ 2 * n ≤
      x.length * x.length * pair x.length + x.length * extra x.length + 2 * x.length.log2 + 18 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  exact (scan x hx x.length 0 _ (by omega)).mono fun v s ⟨b, h1, h2, h3⟩ =>
    ⟨.bool b, h1, Data.says_bool h2, by omega⟩

end BetterBound.Problems.RepeatedNumber
