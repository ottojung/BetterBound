import BetterBound.EveryInput

/-!
# The task of `middle-of-three`

The program takes three numbers from 0 to 7 and returns the middle one: the one that is second
when they are put in order. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.MiddleOfThree

/-- `m` is the second of the numbers `a`, `b` and `c` when they are put in order. -/
def Middle (a b c m : Nat) : Prop :=
  ∃ low high, [low, m, high].Perm [a, b, c] ∧ low ≤ m ∧ m ≤ high

/-- The three numbers of input `x`, from 0 to 511. -/
def first (x : Nat) : Nat := x % 8
def second (x : Nat) : Nat := x / 8 % 8
def third (x : Nat) : Nat := x / 64

def args (x : Nat) : List Data := [.int (first x), .int (second x), .int (third x)]

def Correct (x : Nat) (d : Data) : Prop :=
  ∃ m : Nat, d = .int m ∧ Middle (first x) (second x) (third x) m

def middle (a b c : Nat) : Nat := max (min a b) (min (max a b) c)

/-- Every input, with its answer: a program can be run on all of them. -/
def listing : Listing :=
  ⟨512, args, fun x => .int (middle (first x) (second x) (third x))⟩

theorem middle_correct (a b c : Nat) : Middle a b c (middle a b c) := by
  refine ⟨min (min a b) c, max (max a b) c, List.perm_iff_count.mpr fun n => ?_, ?_, ?_⟩ <;>
    unfold middle
  · grind
  · omega
  · omega

/-- There is only one middle number. -/
theorem Middle.unique {a b c m n : Nat} (hm : Middle a b c m) (hn : Middle a b c n) : m = n := by
  obtain ⟨l, h, p, h1, h2⟩ := hm
  obtain ⟨l', h', p', h3, h4⟩ := hn
  have e := (p.trans p'.symm).eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h h' => Nat.le_antisymm h h')
    (by simp; omega) (by simp; omega)
  simp_all

example : middle 6 1 4 = 4 ∧ middle 1 4 6 = 4 ∧ middle 5 2 5 = 5 := by decide

end BetterBound.Problems.MiddleOfThree
