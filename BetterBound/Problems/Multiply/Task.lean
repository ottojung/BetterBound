import BetterBound.Problems.Inputs

/-!
# The task of `multiply`

The program takes two whole numbers with the same number of binary digits and
returns their product. This file uses only Lean's core library.

An input is a list of pairs of bits: the first bits, least significant first,
spell one number a, and the second bits spell the other, b. The row the program
gets holds a's digits, then b's digits, so it is twice as long as the list. The
answer is the number a · b in register 0.
-/

namespace BetterBound.Problems.Multiply

open BetterBound

/-- The first number. -/
def first (x : List (Bool × Bool)) : Nat := ofBits (x.map (·.1))

/-- The second number. -/
def second (x : List (Bool × Bool)) : Nat := ofBits (x.map (·.2))

/-- Register 0 refers to the row of a's digits followed by b's digits. -/
def init (x : List (Bool × Bool)) : State := rowInit (x.map (·.1) ++ x.map (·.2))

/-- A final state is correct if register 0 holds the product. -/
def Correct (x : List (Bool × Bool)) (s : State) : Prop :=
  s.regs 0 = .num ((first x * second x : Nat) : Int)

-- 6 = 0b110 and 5 = 0b101, both with three digits
example : first [(false, true), (true, false), (true, true)] = 6 := rfl
example : second [(false, true), (true, false), (true, true)] = 5 := rfl

end BetterBound.Problems.Multiply
