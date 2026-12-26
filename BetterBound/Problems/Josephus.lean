import BetterBound.Entry
import BetterBound.Problems.Josephus.Reference

/-!
# Problem `josephus`: who is left in the circle?

* **Distribution:** circles have 1,000 people on average: x + 1 people have probability
  (1/1000) · (999/1000)^x.
* **Reference program:** works out the last person in circles of 1, 2, 3 people and so on up to
  all people (`Josephus/Reference.lean`).
-/

namespace BetterBound.Problems.Josephus

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args x := args (x + 1)
  Correct x := Correct (x + 1)
  dist := Nats.geom 999

theorem oneAnswer : problem.OneAnswer := fun _ _ _ h h' => h.trans h'.symm

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 999 := sizedBy_nat 999

/-- The program's bound, as polynomials in n and its logarithm. -/
theorem bound (n : ℕ) : 17 * n + 4 * logs (n + 1) + (n + 1).log2 + 7 ≤
    Lists.polyAt [7, 13] n + Lists.polyAt [9, 4] n * (1 * n + 1).log2 := by
  have := logs_le (n + 1)
  simp only [Lists.polyAt, one_mul, add_zero, mul_zero]; linarith

/-- The reference program takes at most 56,853 steps on average. -/
theorem reference_certified : Certified problem reference 56853 1 :=
  sizedBy.certify [7, 13] [9, 4] 1 1 10
    (by decide +kernel) (by decide +kernel) trivial
    (fun x : ℕ => (spec x).mono fun d n ⟨h1, h2⟩ => ⟨h1, h2.trans (bound x)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "josephus"
  title := "Who is left in the circle?"
  summary := "People numbered 1, 2, ..., n stand in a circle. Going round from person 1, every \
    second person who is still there steps out: 2, 4, 6 and so on, until one person is left. \
    The program takes n, 1 or more, and returns the number of the last person. The mean of n \
    is 1,000: x + 1 people have probability (1/1000) * (999/1000)^x."
  budget := 2000000
  sample := [.int 5]

end BetterBound.Problems.Josephus
