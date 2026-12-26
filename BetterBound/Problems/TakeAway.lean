import BetterBound.Entry
import BetterBound.Problems.TakeAway.Reference

/-!
# Problem `take-away`: can the first player win?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
* **Reference program:** works out who wins for every smaller pile first
  (`TakeAway/Reference.lean`).
-/

namespace BetterBound.Problems.TakeAway

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 20 * n + logs n + 6 ≤
    Lists.polyAt [7, 19] n + Lists.polyAt [1, 1] n * (1 * n + 0).log2 := by
  have := logs_le n
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero, mul_one]; linarith

/-- The reference program takes at most 29,972 steps on average. -/
theorem reference_certified : Certified problem reference 29972 1 :=
  sizedBy.certify [7, 19] [1, 1] 1 0 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "take-away"
  title := "Can the first player win?"
  summary := "Two players take turns to take 1, 3 or 4 stones from a pile, and whoever takes \
    the last stone wins. The program takes the number of stones n, 0 or more, and returns #t \
    if the player who moves first can always win, and #f otherwise. With no stones the first \
    player has already lost. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := [.int 7]

end BetterBound.Problems.TakeAway
