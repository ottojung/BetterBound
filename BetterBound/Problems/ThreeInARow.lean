import BetterBound.Problems.Certify
import BetterBound.Problems.ThreeInARow.Reference

/-!
# Problem `three-in-a-row`: has this player won at noughts and crosses?

* **Input:** a board of 3 by 3 squares, row by row, in a row of 9 bits that
  register 0 refers to, 1 for a stone and 0 for none. Every other register
  holds 0.
* **Correct answer:** register 0 holds 1 if three stones stand in a row,
  across, down or diagonally (`Won`), and 0 if not.
* **Distribution:** all 512 boards are equally likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** looks at all eight lines
  (`ThreeInARow/Reference.lean`). The kernel runs it on all 512 boards: it
  takes 33,280 steps in all, so its score is 33,280/512 = 65, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.ThreeInARow

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 512
  init x := init x.val
  Correct x s := Correct x.val s
  dist := PMF.uniformOfFintype (Fin 512)
  sizeCap := 10240

/-- If every run on input `x` halts correctly within `cost x` steps, and the costs
add up to at most `total` over all 512 inputs, the program's score is at most
`total / 512`. With so few inputs, `decide +kernel` can check both by running
the program, as the reference program's proof does. -/
theorem certify_of_runs (p : Scheme.Program) (cost : ℕ → ℕ) (total : ℕ)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x, x < 512 → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ cost x ∧ Correct x (run p.code f (init x)))
    (ht : ((List.range 512).map cost).sum ≤ total) : Certified problem p total 512 :=
  certify_uniform (N := 512) (P := problem) (Equiv.refl _)
    (fun x => by
      change (PMF.uniformOfFintype (Fin 512)) x = _
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin])
    cost total hvalid hsize trivial (fun x => h x.val x.isLt) ht

/-- The reference program's certificate: its score is at most 65 = B₀. -/
theorem reference_certified : Certified problem reference 65 1 :=
  (certify_of_runs reference cost 33280 reference_valid reference_size
    (fun x hx => ⟨fuel, (reference_spec x hx).1, (reference_spec x hx).2.1.le,
      (reference_spec x hx).2.2⟩) total_cost.le).rewrite _ _ (by norm_num) (by norm_num)
    (by norm_num)

end BetterBound.Problems.ThreeInARow
