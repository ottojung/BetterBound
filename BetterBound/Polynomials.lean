/-!
# Polynomials, given by their coefficients, lowest first

Bounds on the steps are written with these, and `polyMean` bounds their mean. The theorems
are in `BetterBound.Expectations`. This file uses only Lean's core library, so all of it can
be worked out with `#eval`.
-/

namespace BetterBound.Lists

/-- The polynomial with coefficients `cs` at `n`. -/
def polyAt : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, n => c + n * polyAt cs n

def factorial : Nat → Nat
  | 0 => 1
  | d + 1 => (d + 1) * factorial d

/-- A bound on the mean of n^d: exact up to d = 2. -/
def powMean (m : Nat) : Nat → Nat
  | 0 => 1
  | 1 => m
  | 2 => m * (2 * m + 1)
  | d => factorial d * (m + 1) ^ d

/-- A bound on the mean of the polynomial, whose lowest coefficient goes with n^d. -/
def meanFrom (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | d, c :: cs => c * powMean m d + meanFrom m (d + 1) cs

/-- A bound on the mean of the polynomial `cs`. -/
def polyMean (m : Nat) (cs : List Nat) : Nat := meanFrom m 0 cs

/-- The sum of two polynomials. -/
def addP : List Nat → List Nat → List Nat
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: addP cs ds

/-- `k` times a polynomial. -/
def scaleP (k : Nat) (cs : List Nat) : List Nat := cs.map (k * ·)

/-- The polynomial at n + 1, as one in n. -/
def succP : List Nat → List Nat
  | [] => []
  | c :: cs => addP [c] (addP (succP cs) (0 :: succP cs))

/-- `2 ^ k` times `cs + ds * log2 (a n + b)`, with a line above the logarithm: the closer
`2 ^ k` is to the usual `a n + b`, the closer the line is to the logarithm there. -/
def logP (cs ds : List Nat) (a b k : Nat) : List Nat :=
  addP (scaleP (2 ^ k) cs) (addP (scaleP (2 ^ k * (k - 1) + b) ds) (0 :: scaleP a ds))

end BetterBound.Lists
