import BetterBound.Data
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The task of `digit-of-pi`

π = 3.14159265… The program takes a whole number n and returns the decimal digit that stands n
places after the point. For n = 0 that is the 3 in front of the point, for n = 1 the 1 right
after it, for n = 2 the 4.

Moving the point of π to the right by n places puts this digit last among those in front of the
point. So it is the last digit of π · 10^n, rounded down.
-/

namespace BetterBound.Problems.DigitOfPi

/-- The digit of π that stands `n` places after the point. -/
noncomputable def digit (n : ℕ) : ℕ := ⌊Real.pi * 10 ^ n⌋₊ % 10

def args (n : ℕ) : List Data := [.int n]

def Correct (n : ℕ) (d : Data) : Prop := d = .int (digit n)

/-- The fourth digit after the point is the 5 of 3.1415. -/
example : digit 4 = 5 := by
  have h : ⌊Real.pi * 10 ^ 4⌋₊ = 31415 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  rw [digit, h]

end BetterBound.Problems.DigitOfPi
