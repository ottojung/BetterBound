import BetterBound.Data

/-!
# The task of `erdos-straus`

The program takes a whole number n of at least 1. It returns three whole numbers a, b and c of
at least 1 with 4/n = 1/a + 1/b + 1/c, as `(vector a b c)`, or `(vector)` if there are none.
Erdős and Straus conjectured that there are for every n of at least 2, and nobody has proved
it. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.ErdosStraus

/-- 4/n = 1/a + 1/b + 1/c, with the fractions cleared: 4abc = n(bc + ac + ab). -/
def Splits (n a b c : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 4 * a * b * c = n * (b * c + a * c + a * b)

/-- 4/n is a sum of three fractions 1/a + 1/b + 1/c. -/
def Representable (n : Nat) : Prop := ∃ a b c, Splits n a b c

/-- The Erdős–Straus conjecture. -/
def Conjecture : Prop := ∀ n, 2 ≤ n → Representable n

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop :=
  (∃ a b c, Splits n a b c ∧ d = .nums [a, b, c]) ∨ (¬ Representable n ∧ d = .nums [])

-- 4/5 = 1/2 + 1/4 + 1/20
example : Correct 5 (.nums [2, 4, 20]) := .inl ⟨2, 4, 20, by unfold Splits; decide, rfl⟩

end BetterBound.Problems.ErdosStraus
