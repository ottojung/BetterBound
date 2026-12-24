import BetterBound.Problems.Inputs

/-!
# The task of `erdos-straus`

The program takes a whole number n of at least 1 and returns three whole numbers
a, b and c of at least 1 with 4/n = 1/a + 1/b + 1/c, or says that there are
none. Erdős and Straus conjectured that there are for every n of at least 2,
and nobody has proved it. This file uses only Lean's core library.

The answer is a row of bits: some number w of 1s, a 0, then a, b and c, each
written with exactly w binary digits, least significant first. Any w that is
big enough will do. If there are no such numbers, the answer is the empty row.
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

/-- The answer row for `a`, `b` and `c`, each written with `w` binary digits. -/
def witness (w a b c : Nat) : List Bool :=
  List.replicate w true ++ false :: (digits w a ++ digits w b ++ digits w c)

/-- A final state is correct if register 0 refers to the row of three numbers
a, b and c with 4/(x + 1) = 1/a + 1/b + 1/c, each fitting in the row's width, or
to the empty row when there are none. -/
def Correct (x : Nat) (s : State) : Prop :=
  (∃ w a b c, Splits (x + 1) a b c ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w ∧
      answerRow s = some (witness w a b c)) ∨
    (¬ Representable (x + 1) ∧ answerRow s = some [])

-- 4/5 = 1/2 + 1/4 + 1/20
example : Representable 5 := ⟨2, 4, 20, by unfold Splits; decide⟩

end BetterBound.Problems.ErdosStraus
