import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.Josephus.Reference

/-!
# Problem `josephus`: who is left in the circle?

* **Input:** the number of people, 1 or more, in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** register 0 holds the number of the last person left when
  every second one steps out (`last`).
* **Distribution:** circles have 1,000 people on average: x + 1 people have
  probability (1/1,000) · (999/1,000)^x.
* **Reference program:** works out the last person's place in circles of 1, 2,
  3 and so on up to all people (`Josephus/Reference.lean`). It takes at most
  `8 x + 6` steps, so its score is at most 7,998, which is the starting record
  B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Josephus

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 999
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 999 := sizedBy_nat 999

/-- The reference program's certificate: its score is at most 7,998 = B₀. -/
theorem reference_certified : Certified problem reference 7998 1 :=
  sizedBy.certify_quadratic 0 8 6 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "josephus"
  title := "Who is left in the circle?"
  summary := "People numbered 1, 2, ..., n stand in a circle. Going round from person \
    1, every second person who is still there steps out: 2, 4, 6 and so on, until one \
    person is left. The program takes n, 1 or more, and returns the number of the last \
    person. The mean of n is 1,000: x + 1 people have probability (1/1000) * \
    (999/1000)^x."
  budget := 2000000
  sample := .num 5

theorem oneAnswer : OneAnswer problem := .number fun _ _ h => h

end BetterBound.Problems.Josephus
