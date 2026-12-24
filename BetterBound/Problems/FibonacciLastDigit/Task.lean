import BetterBound.Problems.Inputs

/-!
# The task of `fibonacci-last-digit`

The Fibonacci numbers start with 0 and 1, and each one after that is the sum of
the two before it: 0, 1, 1, 2, 3, 5, 8, 13, 21, … The program takes a whole
number n and returns the last decimal digit of the n-th one, counting from 0.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FibonacciLastDigit

open BetterBound

/-- The n-th Fibonacci number. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Register 0 holds the number n. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds the last digit of `fib n`. -/
def Correct (n : Nat) (s : State) : Prop := s.regs 0 = .num ((fib n % 10 : Nat) : Int)

example : fib 7 = 13 := rfl

end BetterBound.Problems.FibonacciLastDigit
