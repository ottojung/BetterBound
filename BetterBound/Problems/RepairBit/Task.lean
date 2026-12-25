import BetterBound.EveryInput

/-!
# The task of `repair-bit`

A message of 4 bits is sent as 7 bits: the 4 bits and 3 check bits. Number the
places 1 to 7. The message is in places 3, 5, 6 and 7, and the check bits in
places 1, 2 and 4 make the number of 1s even in each of these groups:

* places 1, 3, 5, 7;
* places 2, 3, 6, 7;
* places 4, 5, 6, 7.

On the way at most one of the 7 bits is flipped. The program takes the 7 bits
that arrive and returns the 7 bits that were sent. This is the Hamming code from
1950. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.RepairBit

open BetterBound

/-- The 7 bits sent for a message of the bits `a`, `b`, `c` and `d`. -/
def encode (a b c d : Bool) : List Bool :=
  [a ^^ b ^^ d, a ^^ c ^^ d, a, b ^^ c ^^ d, b, c, d]

/-- `row` with the bit at place `p` flipped, counting from 1. For `p = 0` nothing
is flipped. -/
def flip (row : List Bool) (p : Nat) : List Bool :=
  match p with
  | 0 => row
  | p + 1 => row.set p (!(row.getD p false))

/-- Input `x`, from 0 to 127, stands for a message, in the 4 lowest binary digits
of `x`, and the place that is flipped, from 0 to 7, in the 3 digits above. This is
what was sent. -/
def sent (x : Nat) : List Bool :=
  match digits 4 x with
  | [a, b, c, d] => encode a b c d
  | _ => []

/-- What arrives. -/
def arrives (x : Nat) : List Bool := flip (sent x) (x / 16)

/-- Register 0 refers to the 7 bits that arrive. -/
def init (x : Nat) : State := rowInit (arrives x)

/-- A final state is correct if register 0 refers to the 7 bits that were sent. -/
def Correct (x : Nat) (s : State) : Prop := answerRow s = some (sent x)

/-- Every input, with its answer: the checker can run a program on all of them. -/
def listing : Listing where
  count := 128
  input x := .row (arrives x)
  answer x := .row (sent x)

end BetterBound.Problems.RepairBit
