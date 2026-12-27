import BetterBound.Problems.Multiply
import BetterBound.Certify
import BetterBound.Library.BinaryDigits

/-! # The starting program for `multiply`

It goes through the binary digits of the first number. The second number doubles from digit
to digit, and wherever the digit is 1 it is added to the sum.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.Multiply

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- What a round costs with numbers of `w` binary digits, beside the additions of numbers
that grow by a digit in every round. -/
def round (w : Nat) : Nat := 23 + 2 * w.log2 + 2 * w

/-- From place `i` on, where `b` and the sum have at most `w + i` digits. -/
theorem add_up (w : Nat) (l : List Bool) (hl : l.length ≤ w) (k i b sum t : Nat)
    (hk : i + k = l.length) (hb : b < 2 ^ (w + i)) (hs : sum < 2 ^ (w + i)) :
    Calls program 0 [.vec 0, .int i, .int b, .int sum] ⟨[l.map .bool], t⟩ fun v s =>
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
    program.Answers (args a b) fun d n =>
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

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 100 := sizedBy_sized Pair 100

/-- The program's bound, as polynomials in the number of digits and its logarithm. -/
theorem bound (w : ℕ) : w * (round w + w) + w.log2 + w + 12 =
    Lists.polyAt [12, 24, 3] w + Lists.polyAt [1, 2] w * (1 * w + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The program takes at most 64,233 steps on average. -/
theorem certificate : Certified problem program 64233 1 :=
  sizedBy.certify [12, 24, 3] [1, 2] 1 0 7 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 x.2.1 x.2.2 x.2.1.isLt x.2.2.isLt).mono
      fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

end Submission
