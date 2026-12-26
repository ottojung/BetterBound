import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.ThreeSat.Reference

/-!
# Problem `three-sat`: can these conditions all be true at once?

* **Input:** conditions on 12 unknowns, each saying that at least one of three
  statements holds, where a statement says that an unknown is true or false. A
  statement is 5 bits (the unknown's number in 4 bits, the lower bit first, then
  the value), a condition 15 bits, and the conditions follow one another in a row
  that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 holds 1 if some choice of the 12 unknowns makes
  every condition hold, and 0 if none does.
* **Distribution:** there are 51 conditions on average, about 4.26 for each
  unknown, where random puzzles are hardest to settle. The number of conditions
  is m with probability (1/52) · (51/52)^m, and all lists of m conditions are
  equally likely.
* **Reference program:** tries all 4,096 choices in turn, and checks each one
  condition by condition (`ThreeSat/Reference.lean`). It takes at most
  `425,984 m + 348,199` steps, so its score is at most 22,073,383, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeSat

open BetterBound

/-- A condition as the input gives it: three unknowns, each with its value. -/
abbrev Cond := Fin 12 × Bool × Fin 12 × Bool × Fin 12 × Bool

/-- The condition it stands for. -/
def Cond.clause (c : Cond) : Clause :=
  (⟨c.1.val, c.2.1⟩, ⟨c.2.2.1.val, c.2.2.2.1⟩, ⟨c.2.2.2.2.1.val, c.2.2.2.2.2⟩)

def clauses (x : List Cond) : List Clause := x.map Cond.clause

theorem valid_clauses (x : List Cond) : Valid (clauses x) := by
  intro c h
  simp only [clauses, List.mem_map] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨d.1.isLt, d.2.2.1.isLt, d.2.2.2.2.1.isLt⟩

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := List Cond
  init x := init (clauses x)
  Correct x s := Correct (clauses x) s
  dist := Lists.geomUniform Cond 51
  sizeCap := 10240

/-- If every run on m conditions halts correctly within `a m + b` steps, the
program is correct and its score is at most `51 a + b`. -/
theorem certify_of_linear (p : Scheme.Program) (a b : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ cs : List Clause, Valid cs → ∃ f, (run p.code f (init cs)).status = .halted ∧
      (run p.code f (init cs)).steps ≤ a * cs.length + b ∧ Correct cs (run p.code f (init cs))) :
    Certified problem p (51 * a + b) 1 := by
  refine certify_of_bound problem p (fun (x : List Cond) => (a : ℝ≥0∞) * x.length + b) _ 1
    hvalid hsize trivial (fun (x : List Cond) => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h (clauses x) (valid_clauses x)
    have hl : (clauses x).length = x.length := by simp [clauses]
    rw [hl] at hs
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    refine le_trans (Lists.expect_quadratic_le Cond 51 _ 0 a b (fun l => by simp)) (le_of_eq ?_)
    push_cast; ring

/-- The reference program's certificate: its score is at most 22,073,383 = B₀. -/
theorem reference_certified : Certified problem reference 22073383 1 :=
  certify_of_linear reference 425984 348199 reference_valid reference_size reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-sat"
  title := "Can these conditions all be true at once? (3-SAT)"
  summary := "The program takes conditions on 12 unknowns, each true or false. A \
    condition says that at least one of three statements holds, where a \
    statement says that an unknown is true or false: 5 bits, the unknown's \
    number in 4 bits with the lower bit first, then the value. The vector \
    holds the conditions one after another, 15 bits each. The program \
    returns 1 if some choice of the 12 unknowns makes every condition hold, \
    and 0 if none does. There are 51 conditions on average: m has \
    probability (1/52) * (51/52)^m, and all lists of m conditions are \
    equally likely."
  budget := 2000000
  sample := .bits "00001100 01010000 00001100 101001"

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.ThreeSat
