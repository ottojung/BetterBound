import BetterBound.Problems.Inputs

/-!
# The task of `josephus`

People 1, 2, …, n stand in a circle. Starting at person 1, every second person
who is still there steps out: 2, 4, 6, and so on round the circle, until one is
left. The program takes n, at least 1, and returns the number of the last
person. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Josephus

open BetterBound

/-- The last person left of the people in a circle, `a` being the next to be
passed over: `a` stays and goes to the back of the line, and `b` steps out. -/
def last : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: _ :: rest => last (rest ++ [a])
termination_by l => l.length
decreasing_by simp

/-- Input `x` stands for a circle of `x + 1` people. Register 0 holds their
number. -/
def init (x : Nat) : State := numInit (x + 1)

/-- A final state is correct if register 0 holds the number of the last person
left of 1, 2, …, x + 1. -/
def Correct (x : Nat) (s : State) : Prop :=
  s.regs 0 = .num ((last (List.range' 1 (x + 1)) : Nat) : Int)

-- of five people, 2, 4, 1 and 5 step out
example : last [1, 2, 3, 4, 5] = 3 := by decide +kernel

end BetterBound.Problems.Josephus
