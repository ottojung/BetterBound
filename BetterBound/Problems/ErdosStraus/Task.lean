import BetterBound.Problems.Inputs

/-!
# The task of `erdos-straus`

The program takes a whole number n of at least 1 and returns 1 if 4/n can be
written as 1/a + 1/b + 1/c with whole numbers a, b and c of at least 1, and 0 if
it cannot. Erdős and Straus conjectured that it can for every n of at least 2,
and nobody has proved it. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

open BetterBound

/-- 4/n = 1/a + 1/b + 1/c, with the fractions cleared: 4abc = n(bc + ac + ab). -/
def Splits (n a b c : Nat) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a * b * c = n * (b * c + a * c + a * b)

/-- 4/n is a sum of three fractions 1/a + 1/b + 1/c. -/
def Representable (n : Nat) : Prop := ∃ a b c, Splits n a b c

/-- The Erdős–Straus conjecture. -/
def Conjecture : Prop := ∀ n, 2 ≤ n → Representable n

/-- Input `x` stands for the number `x + 1`, which register 0 holds; every other
register holds 0. -/
def init (x : Nat) : State := numInit (x + 1)

/-- A final state is correct if register 0 holds 1 when 4/(x + 1) is a sum of
three such fractions, and 0 when it is not. -/
def Correct (x : Nat) (s : State) : Prop := answers (Representable (x + 1)) s

-- 4/5 = 1/2 + 1/4 + 1/20
example : Representable 5 := ⟨2, 4, 20, by unfold Splits; decide⟩

end BetterBound.Problems.ErdosStraus
