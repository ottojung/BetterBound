import BetterBound.Problems.Josephus
import BetterBound.Certify
import BetterBound.Library.Counting

/-! # The starting program for `josephus`

It works out the last person in circles of 1, 2, 3 people and so on up to n. In a circle of
one more person, the first two people have their turn, and then the smaller circle begins at
person 3. So the last person's number is 2 more than in the smaller circle, counted round the
circle.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.Josephus

namespace Submission

def program : Program := scheme_file! "program.scm"

/-- The number of the last person in a circle of n + 1 people. -/
def survivor : Nat → Nat
  | 0 => 1
  | n + 1 => if survivor n = n + 1 then 1 else survivor n + 2

theorem survivor_le (n : Nat) : 1 ≤ survivor n ∧ survivor n ≤ n + 1 := by
  induction n with
  | zero => decide
  | succ n ih => unfold survivor; split <;> omega

theorem last_eq : ∀ (n : Nat) (l : List Nat), l.length = n + 1 →
    l[survivor n - 1]? = some (last l) := by
  intro n
  induction n with
  | zero =>
    intro l hl
    match l, hl with
    | [a], _ => simp [survivor, last]
  | succ n ih =>
    intro l hl
    match l, hl with
    | a :: b :: rest, hl =>
      have hr : rest.length = n := by simpa using hl
      have h := ih (rest ++ [a]) (by simp [hr])
      rw [last, ← h, survivor]
      have := survivor_le n
      split
      · next e => simp [show survivor n - 1 = rest.length by omega]
      · next e =>
        rw [List.getElem?_append_left (by omega),
          show survivor n + 2 - 1 = survivor n - 1 + 2 by omega]
        simp

/-- `grow` from a circle of `i + 1` people, with `k` more people to come. -/
theorem grow_spec {n : Nat} (k : Nat) : ∀ i t, i + k = n →
    Calls program 0 [.int (i + 1 : Nat), .int (survivor i), .int (n + 1 : Nat)] ⟨[], t⟩ fun v s =>
      v = .int (survivor n) ∧
        s.steps + 4 * logs (i + 1) ≤ t + 17 * k + 4 * logs (n + 1) + (n + 1).log2 + 6 := by
  induction k with
  | zero =>
    intro i t h
    obtain rfl : i = n := by omega
    have h1 : shorter (i + 1 : Nat) (i + 1 : Nat) ≤ (i + 1).log2 := shorter_log (by omega)
    enter
    omega
  | succ k ih =>
    intro i t h
    have hs := survivor_le i
    have h1 : shorter (i + 1 : Nat) (n + 1 : Nat) ≤ (i + 2).log2 := shorter_log (by omega)
    have h2 : longest (i + 1 : Nat) 1 (i + 2 : Nat) ≤ (i + 2).log2 :=
      longest_log (by omega) (by omega) (by omega)
    have h3 : shorter (survivor i) (i + 1 : Nat) ≤ (i + 2).log2 := shorter_log (by omega)
    have h4 : logs (i + 1 + 1) = logs (i + 1) + (i + 2).log2 := rfl
    have ih := ih (i + 1)
    rw [survivor] at ih
    enter
    rw [ite_eq_right (by omega)]
    split
    · next e =>
      rw [ite_eq_left (by omega)] at ih
      exact (ih _ (by omega)).mono fun v s ⟨h5, h6⟩ => ⟨h5, by omega⟩
    · next e =>
      have h5 : longest (survivor i) 2 (survivor i + 2 : Nat) ≤ (i + 2).log2 :=
        longest_log (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at ih
      exact (ih _ (by omega)).mono fun v s ⟨h6, h7⟩ => ⟨h6, by omega⟩

/-- The program is right for x + 1 people, and this is how many steps it takes at most. -/
theorem spec (x : Nat) : program.Answers (args (x + 1)) fun d n =>
    Correct (x + 1) d ∧ n ≤ 17 * x + 4 * logs (x + 1) + (x + 1).log2 + 7 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (grow_spec x 0 _ (by omega)).mono fun v s ⟨h1, h2⟩ => ⟨.int _, h1, ?_, by omega⟩
  have hl := last_eq x (List.range' 1 (x + 1)) (by simp)
  have := survivor_le x
  rw [List.getElem?_range' (by omega)] at hl
  rw [Correct, ← Option.some.inj hl, show 1 + 1 * (survivor x - 1) = survivor x by omega]

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 999 := sizedBy_nat 999

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 17 * n + 4 * logs (n + 1) + (n + 1).log2 + 7 ≤
    Lists.polyAt [7, 13] n + Lists.polyAt [9, 4] n * (1 * n + 1).log2 := by
  have := logs_le (n + 1)
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero]; linarith

/-- The program takes at most 56,853 steps on average. -/
theorem certificate : Certified problem program 56853 1 :=
  sizedBy.certify [7, 13] [9, 4] 1 1 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

end Submission
