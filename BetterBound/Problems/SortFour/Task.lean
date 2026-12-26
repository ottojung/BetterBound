import BetterBound.EveryInput
import BetterBound.Problems.Sorted

/-!
# The task of `sort-four`

The program takes a vector of four numbers from 0 to 3, and returns a vector of the same
numbers from the smallest to the largest. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.SortFour

/-- The four numbers of input `x`, from 0 to 255. -/
def nums (x : Nat) : List Nat := [x % 4, x / 4 % 4, x / 16 % 4, x / 64]

def args (x : Nat) : List Data := [.nums (nums x)]

def Correct (x : Nat) (d : Data) : Prop := d.Sorts (nums x)

/-- The numbers 0 to 3, each as often as it is in `l`. -/
def inOrder (l : List Nat) : List Nat := (List.range 4).flatMap fun n => List.replicate (l.count n) n

/-- Every input, with its answer: a program can be run on all of them. -/
def listing : Listing := ⟨256, args, fun x => .nums (inOrder (nums x))⟩

theorem inOrder_correct (x : Nat) (hx : x < 256) : Correct x (.nums (inOrder (nums x))) := by
  have h : ∀ x < 256, (inOrder (nums x)).Perm (nums x) ∧ (inOrder (nums x)).Pairwise (· ≤ ·) := by
    decide +kernel
  exact ⟨_, rfl, h x hx⟩

example : nums 99 = [3, 0, 2, 1] ∧ inOrder [3, 0, 2, 1] = [0, 1, 2, 3] := by decide

end BetterBound.Problems.SortFour
