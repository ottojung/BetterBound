import BetterBound.Problems.Certify
import BetterBound.Problems.BestTrade.Reference

/-!
# Problem `best-trade`: what is the most you could have gained?

* **Input:** a row of days that register 0 refers to, 1 for a day the price
  goes up by 1 and 0 for a day it goes down by 1. Every other register holds
  0.
* **Correct answer:** register 0 holds the largest change of the price over
  any days in a row, and at least 0 (`change`).
* **Distribution:** rows have 1,000 days on average: the length is n with
  probability (1/1,001) · (1,000/1,001)^n, and all of one length are equally
  likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** tries every day to buy on, and follows the price from
  there to the end (`BestTrade/Reference.lean`). It takes at most `5 n² + 11 n
  + 10` steps. The mean of n² is 2,001,000, so its score is at most
  10,016,010, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.BestTrade

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Bool
  init := init
  Correct := Correct
  dist := Lists.geomUniform Bool 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

/-- The reference program's certificate: its score is at most 10,016,010 = B₀. -/
theorem reference_certified : Certified problem reference 10016010 1 :=
  sizedBy.certify_quadratic 5 11 10 one_pos reference_valid reference_size trivial
    fun x => by
      obtain ⟨f, h1, h2, h3⟩ := reference_spec x
      exact ⟨f, h1, by change _ ≤ _; dsimp only [size]; linarith, h3⟩

end BetterBound.Problems.BestTrade
