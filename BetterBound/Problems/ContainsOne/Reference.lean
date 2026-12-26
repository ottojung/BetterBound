import BetterBound.Reader
import BetterBound.Problems.ContainsOne.Task

/-!
# The reference program for `contains-one`

It looks at one place after another and stops at the first `#t`. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.ContainsOne

/-- The reference program. -/
def reference : Program := scheme! "
; look at place i, then at the ones after it
(define (scan bits i)
  (if (= i (vector-length bits))
      #f
      (if (vector-ref bits i)
          #t
          (scan bits (+ i 1)))))

(define (contains-one bits)
  (scan bits 0))"

/-- What a round costs on a vector of `n` cells: 16 steps, and two operations on
numbers up to `n`. -/
def round (n : Nat) : Nat := 16 + 2 * n.log2

theorem scan (x : List Bool) (k i t : Nat) (hk : i + k = x.length) :
    Calls reference 0 [.vec 0, .int i] ⟨[x.map .bool], t⟩ fun v s =>
      v = .bool ((x.drop i).contains true) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 7 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (16 + 2 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map Val.bool)[i]? = some (.bool x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h =>
      exact (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v s ⟨h1, h2⟩ =>
        ⟨by rw [h1, h]; simp, by omega⟩
    · next h =>
      have h : x[i] = true := by simpa using h
      exact ⟨by rw [h]; simp, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Bool) : reference.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * round x.length + x.length.log2 + 8 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  enter
  exact (scan x x.length 0 _ (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.bool _, h1, Data.says_bool (by simp), by omega⟩

end BetterBound.Problems.ContainsOne
