import BetterBound.Problems.Entry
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
  sizedBy.certify_quadratic 5 11 10 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : List Bool => reference_spec x)
      fun x : List Bool => le_of_eq (by simp only [size] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "best-trade"
  title := "What was the best trade?"
  summary := "A price goes up or down by 1 every day. The program takes a vector of \
    bits, one for each day, 1 for up and 0 for down. It returns the most that one \
    purchase and one later sale could have gained: the largest total change over some \
    days in a row, or 0 if no days in a row have a positive total. Vectors have 1,000 \
    days on average: the length is n with probability (1/1001) * (1000/1001)^n, and \
    all of one length are equally likely."
  budget := 2000000
  sample := .bits "10110"

theorem oneAnswer : OneAnswer problem :=
  .unique (q := fun x m => (∃ a b c, x = a ++ b ++ c ∧ change b = m) ∧
      ∀ a b c, x = a ++ b ++ c → change b ≤ m)
    (fun _ _ ⟨m, h, h', e⟩ => ⟨m, ⟨h, h'⟩, e⟩)
    fun _ m n ⟨⟨a, b, c, e, hm⟩, h⟩ ⟨⟨a', b', c', e', hn⟩, h'⟩ => by
      have := h _ _ _ e'
      have := h' _ _ _ e
      omega

end BetterBound.Problems.BestTrade
