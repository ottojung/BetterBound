import BetterBound.Data

/-!
# Lists in order

For the problems that sort. This file uses only Lean's core library.
-/

namespace BetterBound

/-- `d` is a vector of the numbers in `l`, from the smallest to the largest. -/
def Data.Sorts (d : Data) (l : List Nat) : Prop :=
  ∃ l' : List Nat, d = .nums l' ∧ l'.Perm l ∧ l'.Pairwise (· ≤ ·)

theorem Data.nums_inj : ∀ {a b : List Nat}, Data.nums a = Data.nums b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Data.nums] at h
  | _ :: _, [], h => by simp [Data.nums] at h
  | x :: a, y :: b, h => by
    simp only [Data.nums, List.map_cons, Data.vec.injEq, List.cons.injEq, Data.int.injEq,
      Int.natCast_inj] at h
    rw [h.1, nums_inj (a := a) (b := b) (by simp only [Data.nums, h.2])]

/-- There is only one way to put numbers in order. -/
theorem Data.Sorts.unique {d e : Data} {l : List Nat} (hd : d.Sorts l) (he : e.Sorts l) : d = e := by
  obtain ⟨a, rfl, h1, h2⟩ := hd
  obtain ⟨b, rfl, h3, h4⟩ := he
  rw [(h1.trans h3.symm).eq_of_pairwise (fun _ _ _ _ h h' => Nat.le_antisymm h h') h2 h4]

end BetterBound
