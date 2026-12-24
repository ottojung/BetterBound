import BetterBound.Problems.Certify
import BetterBound.Problems.ThreeFriends.Reference

/-!
# Problem `three-friends`: do three people all know each other?

* **Input:** a table that says who knows whom among v people: v 1s, a 0, then
  v · v bits row by row, where the bit in row a, column b is 1 if a and b know
  each other (`table`). Register 0 refers to that row. Every other register
  holds 0.
* **Correct answer:** register 0 holds 1 if there are three people who all
  know each other (`Three`), and 0 if not.
* **Distribution:** groups have 16 people on average: v has probability (1/17)
  · (16/17)^v. Every two people know each other with probability 1/8, all
  independently: an input gives every place of the table a number from 0 to 7,
  and two people know each other when the number at their place is 0.
* **Size cap:** 10,240 bytes.
* **Reference program:** looks up all choices of three people
  (`ThreeFriends/Reference.lean`). It takes at most `11 v³ + 8 v² + 14 v + 24`
  steps. A cost of at most v^d has mean at most d! · 17^d, so its score is at
  most 329,144, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeFriends

open BetterBound

/-- A group of `v` people: a number from 0 to 7 for each place of the table. -/
abbrev Group (v : ℕ) := List.Vector (Fin 8) (v * v)

/-- The places where the number is 0. -/
def bits {v : ℕ} (g : Group v) : List Bool := g.toList.map fun e => decide (e = 0)

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ v, Group v
  init x := init x.1 (bits x.2)
  Correct x s := Correct x.1 (bits x.2) s
  dist := Sized.geomUniform Group 16
  sizeCap := 10240

/-- The size of an input, which decides how likely it is: the number of people. -/
def size (x : problem.Input) : ℕ := x.1

theorem sizedBy : SizedBy problem size 16 := sizedBy_sized Group 16

/-- The reference program's certificate: its score is at most 329,144 = B₀. -/
theorem reference_certified : Certified problem reference 329144 1 :=
  sizedBy.certify_poly [24, 14, 8, 11] reference_valid reference_size trivial fun x => by
    obtain ⟨f, h1, h2, h3⟩ := reference_spec x.1 (bits x.2)
    refine ⟨f, h1, ?_, h3⟩
    simp only [Lists.polyAt, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp only [List.getD_cons_zero, List.getD_cons_succ, size]
    change 1 * (run reference.code f (init x.1 (bits x.2))).steps ≤ _
    nlinarith [h2]

end BetterBound.Problems.ThreeFriends
