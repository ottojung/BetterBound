import BetterBound.Reader
import BetterBound.Problems.Palindrome.Task

/-!
# The reference program for `palindrome`

It goes along the vector from both ends at once, all the way, and compares the two cells each
time. It never stops early. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Palindrome

/-- The reference program. -/
def reference : Program := scheme! "
; are a and b both #t or both #f?
(define (same? a b)
  (if a
      b
      (if b #f #t)))

; i goes up from the start, and j goes down from the end;
; good says whether all cells so far were the same as their partners
(define (compare row i j good)
  (if (= i (vector-length row))
      good
      (compare row (+ i 1) (- j 1)
               (if (same? (vector-ref row i) (vector-ref row j)) good #f))))

(define (palindrome row)
  (compare row 0 (- (vector-length row) 1) #t))"

/-- What a round costs on a vector of `n` cells: 30 steps, and three operations on numbers up to
`n`. -/
def round (n : Nat) : Nat := 30 + 3 * n.log2

theorem same_spec (a b : Bool) (s : State) : Calls reference 0 [.bool a, .bool b] s fun v s' =>
    v = .bool (a == b) ∧ s'.heap = s.heap ∧ s'.steps ≤ s.steps + 4 := by
  enter
  cases a <;> cases b <;> simp

/-- With `k` rounds left, `good` stays `#t` only if the last `k` cells, read backwards, are the
first `k` cells. -/
theorem compare_spec (x : List Bool) (k i t : Nat) (good : Bool) (hk : i + k = x.length) :
    Calls reference 1 [.vec 0, .int i, .int ((k : Int) - 1), .bool good] ⟨[x.map .bool], t⟩
      fun v s => ∃ b, v = .bool b ∧
        (b = true ↔ good = true ∧ ∀ j < k, x[x.length - 1 - j]? = x[j]?) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t good with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have hj : k < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest k 1 ((k : Int) - 1) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (30 + 3 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map Val.bool)[i]? = some (.bool x[i]) := by simp [hi]
    have hd : (x.map Val.bool)[k]? = some (.bool x[k]) := by simp [hj]
    have hlast : (∀ j < k + 1, x[x.length - 1 - j]? = x[j]?) ↔
        (∀ j < k, x[x.length - 1 - j]? = x[j]?) ∧ x[i] = x[k] := by
      have : x[x.length - 1 - k]? = x[k]? ↔ x[i] = x[k] := by
        rw [show x.length - 1 - k = i by omega]; simp [hi, hj]
      rw [Nat.forall_lt_succ_right, this]
    rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
    enter [hc, hd]
    rw [ite_eq_right (by omega)]
    refine (same_spec _ _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, hs⟩
    simp only at hs
    step
    split
    · next h =>
      refine (ih (i + 1) _ false (by omega) (shorter_log (by omega))).mono
        fun v s ⟨b, h3, h4, h5⟩ => ⟨b, h3, ?_, by omega⟩
      rw [h4, hlast]; simp_all
    · next h =>
      refine (ih (i + 1) _ good (by omega) (shorter_log (by omega))).mono
        fun v s ⟨b, h3, h4, h5⟩ => ⟨b, h3, ?_, by omega⟩
      rw [h4, hlast]; simp_all

theorem reverse_iff (x : List Bool) :
    (∀ j < x.length, x[x.length - 1 - j]? = x[j]?) ↔ x.reverse = x := by
  constructor
  · intro h
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < x.length
    · rw [List.getElem?_reverse hj, h j hj]
    · simp [Nat.le_of_not_lt hj]
  · intro h j hj
    rw [← List.getElem?_reverse hj, h]

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Bool) : reference.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * round x.length + 2 * x.length.log2 + 14 := by
  have h : longest x.length 1 ((x.length : Int) - 1) ≤ x.length.log2 := by
    cases x with
    | nil => decide
    | cons a x => exact longest_log (by omega) (by simp) (by simp)
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  enter
  exact (compare_spec x x.length 0 _ true (by omega)).mono fun v s ⟨b, h1, h2, h3⟩ =>
    ⟨.bool b, h1, Data.says_bool (by rw [h2, reverse_iff]; simp), by omega⟩

end BetterBound.Problems.Palindrome
