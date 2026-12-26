import BetterBound.Entry
import BetterBound.Problems.FewestCoins.Reference

/-!
# Problem `fewest-coins`: how few coins make this amount?

* **Distribution:** n has probability (1/1001) · (1000/1001)^n, 1,000 on average.
* **Reference program:** pays with the largest coin that fits, again and again
  (`FewestCoins/Reference.lean`).
-/

namespace BetterBound.Problems.FewestCoins

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000

theorem oneAnswer : problem.OneAnswer := by
  rintro n _ _ ⟨a, rfl, h1, h2⟩ ⟨b, rfl, h3, h4⟩
  rw [le_antisymm (h2 b h3) (h4 a h1)]

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- A bound on 25 times the steps, as polynomials in the amount and a logarithm. -/
theorem bound (n : ℕ) : 25 * (greedy n * perCoin n + 6) ≤
    Lists.polyAt [3949, 29] n + Lists.polyAt [262, 2] n * (1 * n + 77).log2 := by
  have h : 25 * greedy n ≤ n + 131 := by
    have : ∀ r < 25, 25 * (r / 10 + r % 10 / 5 + r % 10 % 5) ≤ r + 131 := by decide
    have := this (n % 25) (Nat.mod_lt n (by omega))
    unfold greedy; omega
  calc _ = 25 * greedy n * perCoin n + 150 := by ring
    _ ≤ (n + 131) * perCoin n + 150 := by gcongr
    _ = _ := by simp only [Lists.polyAt, perCoin, one_mul]; ring

/-- The reference program takes at most 2,306 steps on average. -/
theorem reference_certified : Certified problem reference 2306 1 :=
  sizedBy.certify_times 25 [3949, 29] [262, 2] 1 77 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ =>
      ⟨h1, (Nat.mul_le_mul_left 25 h2).trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fewest-coins"
  title := "How few coins make this amount?"
  summary := "The program takes an amount of n cents, 0 or more, and returns the smallest \
    number of coins that add up to it exactly, with coins of 1, 5, 10 and 25 cents and as \
    many of each as needed. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := [.int 30]

end BetterBound.Problems.FewestCoins
