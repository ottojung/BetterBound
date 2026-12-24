import BetterBound.Problems.Inputs

/-!
# The task of `take-away`

Two players take turns to take 1, 3 or 4 stones from a pile. Whoever takes the
last stone wins. The program takes the number of stones and returns 1 if the
player who moves first can always win, and 0 if the other player can. This file
uses only Lean's core library.
-/

namespace BetterBound.Problems.TakeAway

open BetterBound

/-- The numbers of stones a player may take. -/
def Allowed (m : Nat) : Prop := m = 1 ∨ m = 3 ∨ m = 4

mutual

/-- The player to move can win from a pile of `n`: some move leaves the other
player a losing pile. -/
inductive Wins : Nat → Prop where
  | move (n m : Nat) : Allowed m → m ≤ n → Loses (n - m) → Wins n

/-- The player to move loses from a pile of `n`, whatever they do: every move
leaves the other player a winning pile. With no stones left there is no move,
because the other player has just taken the last one. -/
inductive Loses : Nat → Prop where
  | stuck (n : Nat) : (∀ m, Allowed m → m ≤ n → Wins (n - m)) → Loses n

end

/-- Register 0 holds the number of stones. -/
def init (n : Nat) : State := numInit n

/-- A final state is correct if register 0 holds 1 when the first player can win,
and 0 when not. -/
def Correct (n : Nat) (s : State) : Prop := answers (Wins n) s

end BetterBound.Problems.TakeAway
