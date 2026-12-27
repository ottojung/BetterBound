import BetterBound.Problems.CountOnes
import BetterBound.Certify

/-! # The starting program for `count-ones`

It goes along the vector and adds 1 to a number for every `#t`.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.CountOnes

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- What a round costs on a vector of `n` cells: 21 steps, and three operations on numbers up
to `n`. -/
def round (n : Nat) : Nat := 21 + 3 * n.log2

/-- From place `i` on, with `k` places left and `c` times `#t` so far. -/
theorem look (x : List Bool) (k i c t : Nat) (hk : i + k = x.length) (hc : c ≤ i) :
    Calls program 0 [.vec 0, .int i, .int c] ⟨[x.map .bool], t⟩ fun v s =>
      v = .int (c + (x.drop i).count true : Nat) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i c t with
  | zero =>
    enter
    simp [show i = x.length by omega] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have h2 : longest c 1 (c + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (21 + 3 * x.length.log2) :=
      Nat.succ_mul ..
    have hx : (x.map Val.bool)[i]? = some (.bool x[i]) := by simp [hi]
    enter [hx]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi]
    split
    · next h =>
      exact (ih (i + 1) c _ (by omega) (by omega) (shorter_log (by omega))).mono
        fun v s ⟨h3, h4⟩ => ⟨by rw [h3, h]; simp, by omega⟩
    · next h =>
      have h : x[i] = true := by simpa using h
      exact (ih (i + 1) (c + 1) _ (by omega) (by omega) (shorter_log (by omega))).mono
        fun v s ⟨h3, h4⟩ => ⟨by rw [h3, h, List.count_cons_self]; congr 2; omega, by omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Bool) : program.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * round x.length + x.length.log2 + 9 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_bools]
  enter
  exact (look x x.length 0 0 _ (by omega) (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int (x.count true : Nat), by rw [h1]; simp [Shows], rfl, by omega⟩

theorem sizedBy : SizedBy problem (List.length (α := Bool)) 1000 := sizedBy_length 1000

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 9 =
    Lists.polyAt [9, 21] n + Lists.polyAt [1, 3] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The program takes at most 53,882 steps on average. -/
theorem certificate : Certified problem program 53882 1 :=
  sizedBy.certify [9, 21] [1, 3] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, le_of_le_of_eq h2 (bound _)⟩)
    (by decide +kernel)

end Submission
