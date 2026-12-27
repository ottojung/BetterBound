import BetterBound.Problems.MiddleOfThree
import BetterBound.Certify

/-! # The starting program for `middle-of-three`

It takes the smaller of the first two numbers, and the smaller of their larger one and the third.
The larger of these two is in the middle.
-/

open BetterBound BetterBound.Problems BetterBound.Problems.MiddleOfThree

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem smaller {w a b : Nat} (h : a < 2 ^ w ∨ b < 2 ^ w) (t : Nat) :
    Calls program 0 [.int a, .int b] ⟨[], t⟩ fun v s =>
      v = .int (min a b : Nat) ∧ s.heap = [] ∧ s.steps ≤ t + w + 6 := by
  have := shorter_le (a := a) (b := b) (k := w) (by rw [Nat.pow_succ]; omega)
  enter
  split <;> exact ⟨by congr 2; omega, by omega⟩

theorem larger {w a b : Nat} (h : a < 2 ^ w ∨ b < 2 ^ w) (t : Nat) :
    Calls program 1 [.int a, .int b] ⟨[], t⟩ fun v s =>
      v = .int (max a b : Nat) ∧ s.heap = [] ∧ s.steps ≤ t + w + 6 := by
  have := shorter_le (a := a) (b := b) (k := w) (by rw [Nat.pow_succ]; omega)
  enter
  split <;> exact ⟨by congr 2; omega, by omega⟩

theorem middle (a b c : Nat) : Middle a b c (max (min a b) (min (max a b) c)) := by
  refine ⟨min (min a b) c, max (max a b) c, List.perm_iff_count.mpr fun n => ?_, ?_, ?_⟩
  · grind
  · omega
  · omega

/-- The program is right on numbers below 2^w, and this is how many steps it takes at most. -/
theorem spec (w a b c : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    program.Answers (args a b c) fun d n => Correct a b c d ∧ n ≤ 4 * w + 32 := by
  simp only [Program.Answers, args, putAll, Data.put]
  enter
  refine (smaller (w := w) (.inl ha) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h1⟩
  dsimp only at h1
  step
  refine (larger (w := w) (.inl ha) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h2⟩
  dsimp only at h2
  step
  refine (smaller (w := w) (.inr hc) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h3⟩
  dsimp only at h3
  step
  refine (larger (w := w) (.inl (by omega)) _).mono ?_
  rintro _ ⟨_, _⟩ ⟨rfl, rfl, h4⟩
  dsimp only at h4
  exact ⟨.int (max (min a b) (min (max a b) c) : Nat), rfl, ⟨_, rfl, middle a b c⟩, by dsimp only; omega⟩

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 10 := sizedBy_sized Triple 10

/-- The program takes at most 72 steps on average. -/
theorem certificate : Certified problem program 72 1 :=
  sizedBy.certify [32, 4] [] 0 0 0 (by decide +kernel) (by decide +kernel) trivial
    (fun x => (spec x.1 x.2.1 x.2.2.1 x.2.2.2 x.2.1.isLt x.2.2.1.isLt x.2.2.2.isLt).mono
      fun d n ⟨h1, h2⟩ => ⟨h1, by simp only [Lists.polyAt, size]; omega⟩)
    (by decide +kernel)

end Submission
