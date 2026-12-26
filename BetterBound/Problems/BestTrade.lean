import BetterBound.Entry
import BetterBound.Problems.BestTrade.Reference

/-!
# Problem `best-trade`: what was the best trade?

* **Distribution:** a list has n days with probability (1/1001) · (1000/1001)^n, 1,000 on
  average, and all lists of one length are equally likely.
* **Reference program:** tries every day to buy on, and follows the price from there to the
  end (`BestTrade/Reference.lean`).
-/

namespace BetterBound.Problems.BestTrade

/-- How the price changes each day: `true` stands for a day it goes up. -/
def changes (x : List Bool) : List ℤ := x.map fun up => if up then 1 else -1

/-- The problem. -/
noncomputable def problem : Problem where
  Input := List Bool
  args x := args (changes x)
  Correct x := Correct (changes x)
  dist := Lists.geomUniform Bool 1000

theorem oneAnswer : problem.OneAnswer := by
  rintro x _ _ ⟨m, rfl, ⟨a, b, c, h1, h2⟩, h3⟩ ⟨n, rfl, ⟨a', b', c', h4, h5⟩, h6⟩
  have := h6 a b c h1
  have := h3 a' b' c' h4
  rw [show m = n by omega]

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := List.length (α := Bool)

theorem sizedBy : SizedBy problem size 1000 := sizedBy_length 1000

theorem small (x : List Bool) : Small (changes x) := by
  intro c hc; obtain ⟨up, -, rfl⟩ := List.mem_map.mp hc; cases up <;> decide

/-- The program's bound, twice over, as polynomials in the length and its logarithm. -/
theorem bound (n : ℕ) : n * n * dayCost n + n * extra n + 2 * n.log2 + 18 =
    Lists.polyAt [18, 73, 27] n + Lists.polyAt [2, 10, 4] n * (1 * n + 0).log2 := by
  simp only [Lists.polyAt, dayCost, extra, one_mul, add_zero]; ring

/-- The reference program takes at most 73,001,876 steps on average. -/
theorem reference_certified : Certified problem reference 73001876 1 :=
  sizedBy.certify_times 2 [18, 73, 27] [2, 10, 4] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (spec _ (small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (changes x).length = size x from List.length_map _, bound] at h2
      exact h2⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "best-trade"
  title := "What was the best trade?"
  summary := "A price goes up or down by 1 every day. The program takes a vector with one \
    number for each day, 1 for up and -1 for down. It returns the most that one purchase and \
    one later sale could have gained: the largest total change over some days in a row, or 0 \
    if no days in a row have a positive total. Vectors have 1,000 days on average: the length \
    is n with probability (1/1001) * (1000/1001)^n, and all vectors of one length are equally \
    likely."
  budget := 2000000
  sample := [.ints [1, -1, 1]]

end BetterBound.Problems.BestTrade
