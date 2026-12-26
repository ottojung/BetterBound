import BetterBound.Data

/-!
# The task of `take-away`

Two players take turns to take 1, 3 or 4 stones from a pile. Whoever takes the last stone
wins. The program takes the number of stones and returns `#t` if the player who moves first
can always win, and `#f` if the other player can. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.TakeAway

/-- The numbers of stones a player may take. -/
def Allowed (m : Nat) : Prop := m = 1 ∨ m = 3 ∨ m = 4

mutual

/-- The player to move can win from a pile of `n`: some move leaves the other player a
losing pile. -/
inductive Wins : Nat → Prop where
  | move (n m : Nat) : Allowed m → m ≤ n → Loses (n - m) → Wins n

/-- The player to move loses from a pile of `n`, whatever they do: every move leaves the
other player a winning pile. With no stones left there is no move, because the other player
has just taken the last one. -/
inductive Loses : Nat → Prop where
  | stuck (n : Nat) : (∀ m, Allowed m → m ≤ n → Wins (n - m)) → Loses n

end

def args (n : Nat) : List Data := [.int n]

def Correct (n : Nat) (d : Data) : Prop := d.Says (Wins n)

end BetterBound.Problems.TakeAway
