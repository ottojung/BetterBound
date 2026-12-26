/-!
# Work on all pairs

For programs that go from every place of a list to all later ones. This file uses only Lean's
core library.
-/

namespace BetterBound

/-- Half of `k * k * p` is enough for the pairs of `k` places at `p` steps each: one more place
adds `k * p`. -/
theorem square_succ (k p : Nat) : (k + 1) * (k + 1) * p = k * k * p + 2 * (k * p) + p := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

end BetterBound
