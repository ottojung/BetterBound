import BetterBound.Problems.Certify
import BetterBound.Problems.FewestCoins.Reference

/-!
# Problem `fewest-coins`: how few coins make this amount?

* **Input:** an amount in cents, 0 or more, in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** register 0 holds the smallest number of coins of 1, 5,
  10 and 25 cents that add up to the amount (`Pays`).
* **Distribution:** the amount has mean 1,000: n has probability (1/1,001) ·
  (1,000/1,001)^n.
* **Size cap:** 10,240 bytes.
* **Reference program:** pays with the largest coin that fits, one cent at a
  time (`FewestCoins/Reference.lean`). 25 times its steps are at most `133 n +
  12,000`, so its score is at most 145,000/25 = 5,800, which is the starting
  record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.FewestCoins

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The reference program's certificate: its score is at most 5,800 = B₀. -/
theorem reference_certified : Certified problem reference 5800 1 :=
  (sizedBy.certify_quadratic 0 133 12000 (d := 25) (by norm_num) reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩).rewrite _ _ (by norm_num) (by norm_num) (by norm_num)

end BetterBound.Problems.FewestCoins
