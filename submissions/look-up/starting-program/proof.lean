import BetterBound.Problems.LookUp
import BetterBound.Certify

/-! # The starting program for `look-up`

It looks at one place after another and stops where the number is. It makes no use of the
order.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.LookUp

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- What a round costs on a list of `n` numbers: 29 steps, 9 of them for comparing two
numbers below 1,024, and two operations on numbers up to `n`. -/
def round (n : Nat) : Nat := 29 + 2 * n.log2

theorem scan (n : Nat) (hn : n < 1024) (x : List Nat) (k i t : Nat) (hk : i + k = x.length) :
    Calls program 0 [.int n, .vec 0, .int i] ⟨[x.map fun n : Nat => .int n], t⟩ fun v s =>
      v = .bool ((x.drop i).contains n) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 7 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i t with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : shorter n x[i] ≤ 9 := shorter_le (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (29 + 2 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h => exact ⟨by rw [List.contains_cons, beq_iff_eq.mpr h, Bool.true_or], by omega⟩
    · next h =>
      exact (ih (i + 1) _ (by omega) (shorter_log (by omega))).mono fun v s ⟨h1, h2⟩ =>
        ⟨by rw [h1, List.contains_cons, beq_eq_false_iff_ne.mpr h, Bool.false_or], by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (n : Nat) (hn : n < 1024) (x : List Nat) : program.Answers (args n x) fun d k =>
    Correct n x d ∧ k ≤ x.length * round x.length + x.length.log2 + 9 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  exact (scan n hn x x.length 0 _ (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.bool _, h1, Data.says_bool (by simp), by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 1000 := sizedBy_sized Search 1000

theorem ordered_length {n : ℕ} (l : List.Vector (Fin 1024) n) : (ordered l).length = n := by
  simp [ordered]

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 9 =
    Lists.polyAt [9, 29] n + Lists.polyAt [1, 2] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The program takes at most 50,928 steps on average. -/
theorem certificate : Certified problem program 50928 1 :=
  sizedBy.certify [9, 29] [1, 2] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ x.2.1.isLt _).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [ordered_length, bound] at h2; exact h2⟩)
    (by decide +kernel)

end Submission
