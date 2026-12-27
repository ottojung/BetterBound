import BetterBound.Library.EveryInput

/-!
# The task of `repair-bit`

A message of 4 values, each `#t` or `#f`, is sent as 7 values. Number their places 1 to 7. The
message is in places 3, 5, 6 and 7. The values in places 1, 2 and 4 make the number of `#t`
even in each of these groups:

* places 1, 3, 5, 7;
* places 2, 3, 6, 7;
* places 4, 5, 6, 7.

On the way at most one of the 7 values is flipped. The program takes a vector of the 7 values
that arrive and returns a vector of the 7 values that were sent. This is the Hamming code from
1950. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.RepairBit

/-- What is sent for the message `a`, `b`, `c`, `d`. -/
def encode (a b c d : Bool) : List Bool :=
  [a ^^ b ^^ d, a ^^ c ^^ d, a, b ^^ c ^^ d, b, c, d]

/-- `row` with the value at place `p` flipped, counting from 1. For `p = 0` nothing is
flipped. -/
def flip (row : List Bool) (p : Nat) : List Bool :=
  match p with
  | 0 => row
  | p + 1 => row.modify p (!·)

/-- Input `x`, from 0 to 127, stands for a message, in the 4 lowest binary digits of `x`, and
the place that is flipped, from 0 to 7, in the 3 digits above. This is what was sent. -/
def sent (x : Nat) : List Bool :=
  encode (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3)

/-- What arrives. -/
def arrives (x : Nat) : List Bool := flip (sent x) (x / 16)

def args (x : Nat) : List Data := [.bits (arrives x)]

def answer (x : Nat) : Data := .bits (sent x)

/-- All inputs with their answers, for proofs that go through them. -/
def listing : Listing := ⟨128, args, answer⟩

/-- In what is sent, the number of `#t` is even in each group. -/
example : ∀ a b c d, ∀ group ∈ [[1, 3, 5, 7], [2, 3, 6, 7], [4, 5, 6, 7]],
    (group.countP fun place => (encode a b c d)[place - 1]? = some true) % 2 = 0 := by decide

example : flip [true, true, true, false, false, false, false] 5 =
    [true, true, true, false, true, false, false] := by decide

end BetterBound.Problems.RepairBit
