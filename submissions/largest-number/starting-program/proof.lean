import BetterBound.Problems.LargestNumber
import BetterBound.Certify

/-! # The starting program for `largest-number`

It looks at one number after another and remembers the largest so far.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.LargestNumber

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem larger_spec (a b : Nat) (hb : b < 256) (h : Heap) (t : Nat) :
    Calls program 0 [.int a, .int b] ⟨h, t⟩ fun v s =>
      v = .int (max a b : Nat) ∧ s.heap = h ∧ s.steps ≤ t + 13 := by
  have hc : shorter a b ≤ 7 := shorter_le (by omega)
  enter
  split
  · next h => rw [Nat.max_eq_right (by omega)]; exact ⟨rfl, by omega⟩
  · next h => rw [Nat.max_eq_left (by omega)]; exact ⟨rfl, by omega⟩

/-- What a round costs on a list of `n` numbers: 30 steps, 7 of them for comparing two
numbers below 256, and two operations on numbers up to `n`. -/
def round (n : Nat) : Nat := 30 + 2 * n.log2

theorem scan (x : List Nat) (hx : ∀ a ∈ x, a < 256) (k i best t : Nat) (hk : i + k = x.length) :
    Calls program 1 [.vec 0, .int i, .int best] ⟨[x.map fun n : Nat => .int n], t⟩ fun v s =>
      v = .int (max best (largest (x.drop i)) : Nat) ∧
        s.steps ≤ t + k * round x.length + x.length.log2 + 8 := by
  have he : shorter i x.length ≤ x.length.log2 := shorter_log (by omega)
  induction k generalizing i best t with
  | zero =>
    enter
    simp [show i = x.length by omega, largest] at he ⊢; omega
  | succ k ih =>
    have hi : i < x.length := by omega
    have h1 : longest i 1 (i + 1 : Nat) ≤ x.length.log2 := longest_log (by omega) (by omega) (by omega)
    have hr : (k + 1) * round x.length = k * round x.length + (30 + 2 * x.length.log2) :=
      Nat.succ_mul ..
    have hc : (x.map fun n : Nat => Val.int n)[i]? = some (.int x[i]) := by simp [hi]
    enter [hc]
    rw [ite_eq_right (by omega), List.drop_eq_getElem_cons hi, largest, ← Nat.max_assoc]
    refine (larger_spec best x[i] (hx _ (List.getElem_mem hi)) _ _).mono ?_
    rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
    step
    exact (ih (i + 1) _ _ (by omega) (shorter_log (by omega))).mono fun v s ⟨h3, h4⟩ =>
      ⟨h3, by simp only at h2; omega⟩

/-- The program is right, and this is how many steps it takes at most. -/
theorem spec (x : List Nat) (hx : ∀ a ∈ x, a < 256) : program.Answers (args x) fun d n =>
    Correct x d ∧ n ≤ x.length * round x.length + x.length.log2 + 9 := by
  simp only [Program.Answers, args, putAll, Data.put, putAll_nats]
  enter
  exact (scan x hx x.length 0 0 _ (by omega)).mono fun v s ⟨h1, h2⟩ =>
    ⟨.int (largest x), by rw [h1]; simp [Shows], rfl, by omega⟩

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Fin 256)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List (Fin 256)) : ∀ a ∈ x.map Fin.val, a < 256 := by
  intro n hn; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hn; exact k.isLt

/-- The program's bound, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * round n + n.log2 + 9 =
    Lists.polyAt [9, 30] n + Lists.polyAt [1, 2] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, round, one_mul, add_zero]; ring

/-- The program takes at most 51,928 steps on average. -/
theorem certificate : Certified problem program 51928 1 :=
  sizedBy.certify [9, 30] [1, 2] 1 0 10 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

end Submission
