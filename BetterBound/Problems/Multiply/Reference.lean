import BetterBound.Reader
import BetterBound.Rules
import BetterBound.Problems.BinaryDigits
import BetterBound.Problems.Multiply.Task

/-!
# The reference program for `multiply`: multiplication on paper, in binary

It goes through the binary digits of the first number. The second number doubles from digit
to digit, and wherever the digit is 1 it is added to the sum. This file uses only Lean's
core library.
-/

namespace BetterBound.Problems.Multiply

/-- The reference program. -/
def reference : Program := scheme! "
; look at the digits of the first number from place i on: b doubles from place to place,
; and is added to the sum where the digit is #t
(define (add-up digits i b sum)
  (if (= i (vector-length digits))
      sum
      (add-up digits (+ i 1) (+ b b)
        (if (vector-ref digits i) (+ sum b) sum))))

(define (multiply a b)
  (add-up (number->vector a) 0 b 0))"

/-- What a round costs with numbers of `w` binary digits, beside the additions of numbers
that grow by a digit in every round. -/
def round (w : Nat) : Nat := 23 + 2 * w.log2 + 2 * w

/-- From place `i` on, where `b` and the sum have at most `w + i` digits. -/
theorem add_up (w : Nat) (l : List Bool) (hl : l.length ≤ w) (k i b sum t : Nat)
    (hk : i + k = l.length) (hb : b < 2 ^ (w + i)) (hs : sum < 2 ^ (w + i)) :
    Calls reference 0 [.vec 0, .int i, .int b, .int sum] ⟨[l.map .bool], t⟩ fun v s =>
      v = .int (sum + ofBits (l.drop i) * b : Nat) ∧
        s.steps ≤ t + k * (round w + (2 * i + k)) + w.log2 + 8 := by
  have he : shorter i l.length ≤ w.log2 := shorter_log (by omega)
  induction k generalizing i b sum t with
  | zero =>
    enter
    simp [show i = l.length by omega, ofBits] at he ⊢; omega
  | succ k ih =>
    have hi : i < l.length := by omega
    have hp : 2 ^ (w + (i + 1)) = 2 ^ (w + i) * 2 := by rw [← Nat.add_assoc, Nat.pow_succ]
    have hq : 2 ^ (w + i + 1) = 2 ^ (w + i) * 2 := Nat.pow_succ ..
    have h1 : longest i 1 (i + 1 : Nat) ≤ w.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest b b (b + b : Nat) ≤ w + i := longest_le (by omega) (by omega) (by omega)
    have h3 : longest sum b (sum + b : Nat) ≤ w + i := longest_le (by omega) (by omega) (by omega)
    have hr : (k + 1) * (round w + (2 * i + (k + 1))) =
        k * (round w + (2 * (i + 1) + k)) + (24 + 2 * w.log2 + 2 * w + 2 * i) := by
      simp only [round, Nat.succ_mul, Nat.mul_add]; omega
    have hc : (l.map Val.bool)[i]? = some (.bool l[i]) := by simp [hi]
    have hd : ofBits (l.drop i) = l[i].toNat + 2 * ofBits (l.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons hi]; rfl
    enter [hc]
    rw [ite_eq_right (by omega), hd]
    split
    · next h =>
      exact (ih (i + 1) (b + b) sum _ (by omega) (by omega) (by omega)
        (shorter_log (by omega))).mono fun v s ⟨h1, h2⟩ =>
          ⟨by rw [h1, h]; simp only [Bool.toNat_false, Nat.zero_add, Nat.mul_add,
            Nat.add_mul, Nat.two_mul], by omega⟩
    · next h =>
      have h : l[i] = true := by simpa using h
      exact (ih (i + 1) (b + b) (sum + b) _ (by omega) (by omega) (by omega)
        (shorter_log (by omega))).mono fun v s ⟨h1, h2⟩ =>
          ⟨by rw [h1, h]; simp only [Bool.toNat_true, Nat.one_mul, Nat.mul_add,
            Nat.add_mul, Nat.two_mul, Nat.add_assoc], by omega⟩

/-- The program is right, and this is how many steps it takes at most on numbers of up to
`w` binary digits. -/
theorem spec (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    reference.Answers (args a b) fun d n =>
      Correct a b d ∧ n ≤ w * (round w + w) + w.log2 + w + 12 := by
  simp only [Program.Answers, args, putAll, Data.put]
  have hl := length_toBits_le ha
  enter
  refine (add_up w (toBits a) hl (toBits a).length 0 b 0 _ (by omega) hb
    (Nat.two_pow_pos _)).mono fun v s ⟨h1, h2⟩ => ⟨.int (a * b : Nat), ?_, rfl, ?_⟩
  · rw [h1]; simp [ofBits_toBits, Shows]
  · have := Nat.mul_le_mul hl (Nat.add_le_add_left hl (round w))
    rw [Nat.mul_zero, Nat.zero_add] at h2
    omega

end BetterBound.Problems.Multiply
