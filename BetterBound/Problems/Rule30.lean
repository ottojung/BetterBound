import BetterBound.Entry
import BetterBound.Problems.Rule30.Reference

/-!
# Problem `rule-30`: is the middle cell black?

* **Distribution:** n has probability (1/100001) · (100000/100001)^n, 100,000 on average.
* **Reference program:** plays all n steps on a row of 2n + 2 cells (`Rule30/Reference.lean`).
-/

namespace BetterBound.Problems.Rule30

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 100000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 100000 := sizedBy_nat 100000

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : n * perStep n + 2 * n + 2 * (2 * n + 2).log2 + 21 ≤
    Lists.polyAt [21, 55, 62] n + Lists.polyAt [2, 11, 8] n * (2 * n + 2).log2 := by
  have h : perStep n ≤ 62 * n + 53 + (8 * n + 11) * (2 * n + 2).log2 := by
    have h1 := logs_le (2 * n + 1)
    have h2 : (2 * n + 1 + 1) * (2 * n + 1).log2 ≤ (2 * n + 2) * (2 * n + 2).log2 :=
      Nat.mul_le_mul_left _ (log2_mono (by omega))
    unfold perStep; linarith
  calc _ ≤ n * (62 * n + 53 + (8 * n + 11) * (2 * n + 2).log2) + 2 * n +
        2 * (2 * n + 2).log2 + 21 := by gcongr
    _ = _ := by simp only [Lists.polyAt]; ring

/-- The reference program takes at most 4,303,158,311,624 steps on average. -/
theorem reference_certified : Certified problem reference 4303158311624 1 :=
  sizedBy.certify [21, 55, 62] [2, 11, 8] 2 2 19
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "rule-30"
  title := "Is the middle cell black?"
  summary := "An endless line of cells starts all white, apart from one black cell. At each step \
    every cell gets a new colour from the old colours: it turns black if exactly one of these \
    is true: its left neighbour is black; it or its right neighbour is black. This is Stephen \
    Wolfram's Rule 30. The program takes a number of steps n, 0 or more, and returns #t if the \
    cell that was black at the start is black after n steps, and #f otherwise. The mean of n \
    is 100,000: n has probability (1/100001) * (100000/100001)^n."
  budget := 2000000
  sample := [.int 3]

end BetterBound.Problems.Rule30
