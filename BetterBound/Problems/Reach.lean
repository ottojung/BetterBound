import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.Reach.Reference

/-!
# Problem `reach`: can you drive from the first town to the last?

* **Input:** a map of v towns: v 1s, a 0, then a grid of v · v bits, row by row,
  where the bit in row i, column j is 1 if there is a one-way road from town i to
  town j. Register 0 refers to that row. Every other register holds 0.
* **Correct answer:** register 0 holds 1 if you can drive from town 0 to town
  v − 1 along the roads, and 0 if you cannot.
* **Distribution:** maps have 16 towns on average: v − 1 has probability
  (1/16) · (15/16)^(v − 1). Each road is there with probability 1/8, all
  independently: an input gives each road a number from 0 to 7, and the road is
  there when its number is 0.
* **Reference program:** marks town 0, then sweeps all the roads v times, marking
  the end of every road that starts at a marked town (`Reach/Reference.lean`).
  It takes at most `8 v³ + 6 v² + 13 v + 25` steps. A cost of at most v^d has
  mean at most d! · 16^d, so its score is at most 199,913, which is the starting
  record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Reach

open BetterBound

/-- A map of n + 1 towns: a number from 0 to 7 for each road. -/
abbrev Roads (n : ℕ) := List.Vector (Fin 8) ((n + 1) * (n + 1))

/-- The grid of roads: a road is there when its number is 0. -/
def grid {n : ℕ} (r : Roads n) : List Bool := r.toList.map fun e => decide (e = 0)

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Σ n, Roads n
  init x := init (x.1 + 1) (grid x.2)
  Correct x s := Correct (x.1 + 1) (grid x.2) s
  dist := Sized.geomUniform Roads 15
  sizeCap := 10240

/-- If every run on a map of v towns halts correctly within the polynomial `cs`
of v (lowest coefficient first), the program is correct and its score is at
most `Lists.polyMean 15 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ v (roads : List Bool), 1 ≤ v → roads.length = v * v → ∃ f,
      (run p.code f (init v roads)).status = .halted ∧
      (run p.code f (init v roads)).steps ≤ Lists.polyAt cs v ∧
      Correct v roads (run p.code f (init v roads))) :
    Certified problem p (Lists.polyMean 15 cs) 1 := by
  refine certify_of_bound problem p (fun x => (Lists.polyAt cs (x.1 + 1) : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h (x.1 + 1) (grid x.2) (by omega) (by simp [grid])
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Sized.expect_poly_succ_le Roads 15 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most 199,913 = B₀. -/
theorem reference_certified : Certified problem reference 199913 1 :=
  certify_of_poly reference [25, 13, 6, 8] reference_valid reference_size fun v roads hv hr => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec v roads hv hr
    refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
    simp [Lists.polyAt, List.range_succ]
    ring

/-- What the site says about the problem. -/
def entry : Entry where
  id := "reach"
  title := "Can you drive from the first town to the last?"
  summary := "The program takes a map of v towns with one-way roads: a vector of v 1s, \
    a 0, then a grid of v * v bits, row by row, where the bit in row i, \
    column j is 1 if there is a road from town i to town j. It returns 1 if \
    you can drive from town 0 to town v - 1, and 0 if you cannot. Maps have \
    16 towns on average: v - 1 has probability (1/16) * (15/16)^(v - 1). \
    Each road is there with probability 1/8, all independently."
  budget := 2000000
  sample := .bits "1110010001000"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.Reach
