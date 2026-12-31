import BetterBound.Data

/-!
# The task of `fibonacci-number`

The Fibonacci numbers start with 0 and 1, and each one after that is the sum of the two
before it: 0, 1, 1, 2, 3, 5, 8, 13, 21, … The program takes a whole number n and returns the
n-th one, all of it, counting from 0. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.FibonacciNumber

/-- The n-th Fibonacci number. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d = .int (fib n)

example : fib 10 = 55 := rfl

end BetterBound.Problems.FibonacciNumber
