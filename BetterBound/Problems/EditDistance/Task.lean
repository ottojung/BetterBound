import BetterBound.Problems.Inputs

/-!
# The task of `edit-distance`

How different are two strands of DNA? The program takes two strands, written
in the letters A, C, G and T, and returns the fewest single-letter changes that
turn the first into the second, where a change puts in one letter, takes out one
letter, or replaces one letter with another. This number is the edit distance,
or Levenshtein distance. This file uses only Lean's core library.

A letter is a number from 0 to 3 (A, C, G, T) written as two bits, the lower bit
first. The row the program gets starts with as many 1s as the first strand has
letters, then a 0, then the first strand's letters, then the second strand's.
The answer is the distance, a number in register 0.
-/

namespace BetterBound.Problems.EditDistance

open BetterBound

/-- The distance from `a :: s` to each `t`, given the distance `ds` from `s` to
each strand: the last change is taking out `a`, putting in `t`'s first letter,
or matching or replacing `a` with it. -/
def step (a : Nat) (s : List Nat) (ds : List Nat → Nat) : List Nat → Nat
  | [] => s.length + 1
  | b :: t => min (min (ds (b :: t) + 1) (step a s ds t + 1)) (ds t + if a = b then 0 else 1)

/-- The fewest changes that turn `s` into `t`. -/
def distance : List Nat → List Nat → Nat
  | [], t => t.length
  | a :: s, t => step a s (distance s) t

theorem distance_nil (t : List Nat) : distance [] t = t.length := rfl
theorem distance_cons_nil (a : Nat) (s : List Nat) : distance (a :: s) [] = s.length + 1 := rfl
theorem distance_cons_cons (a b : Nat) (s t : List Nat) :
    distance (a :: s) (b :: t) =
      min (min (distance s (b :: t) + 1) (distance (a :: s) t + 1))
        (distance s t + if a = b then 0 else 1) := rfl

/-- A strand as a row, two bits per letter, the lower bit first. -/
def row (s : List Nat) : List Bool := s.flatMap fun a => digits 2 a

/-- Register 0 refers to `s.length` 1s, a 0, then the two strands. -/
def init (s t : List Nat) : State :=
  rowInit (List.replicate s.length true ++ false :: (row s ++ row t))

/-- A final state is correct if register 0 holds the distance. -/
def Correct (s t : List Nat) (st : State) : Prop := st.regs 0 = .num (distance s t : Int)

-- ACGT to AGT takes one change: take out the C.
example : distance [0, 1, 2, 3] [0, 2, 3] = 1 := by decide
example : distance [0, 1] [2, 3] = 2 := by decide

end BetterBound.Problems.EditDistance
