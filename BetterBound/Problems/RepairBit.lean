import BetterBound.Problems.Certify
import BetterBound.Problems.RepairBit.Reference

/-!
# Problem `repair-bit`: what was sent, if one bit may be wrong?

* **Input:** the 7 bits that arrive, in a row that register 0 refers to
  (`arrives`). Every other register holds 0.
* **Correct answer:** register 0 refers to a row of the 7 bits that were sent
  (`sent`).
* **Distribution:** all 16 messages, each with one of the 7 bits flipped or
  none, are equally likely: 128 inputs.
* **Size cap:** 10,240 bytes.
* **Reference program:** counts the 1s of the three groups and flips the bit
  they point to (`RepairBit/Reference.lean`). The kernel runs it on all 128
  inputs: it takes 10,184 steps in all, so its score is 10,184/128 = 1,273/16,
  about 79.6, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.RepairBit

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 128
  init x := init x.val
  Correct x s := Correct x.val s
  dist := PMF.uniformOfFintype (Fin 128)
  sizeCap := 10240

/-- If every run on input `x` halts correctly within `cost x` steps, and the costs
add up to at most `total` over all 128 inputs, the program's score is at most
`total / 128`. With so few inputs, `decide +kernel` can check both by running
the program, as the reference program's proof does. -/
theorem certify_of_runs (p : Scheme.Program) (cost : ℕ → ℕ) (total : ℕ)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x, x < 128 → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ cost x ∧ Correct x (run p.code f (init x)))
    (ht : ((List.range 128).map cost).sum ≤ total) : Certified problem p total 128 :=
  certify_uniform (N := 128) (P := problem) (Equiv.refl _)
    (fun x => by
      change (PMF.uniformOfFintype (Fin 128)) x = _
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin])
    cost total hvalid hsize trivial (fun x => h x.val x.isLt) ht

/-- The reference program's certificate: its score is at most 10,184/128, which is
1,273/16 = B₀. -/
theorem reference_certified : Certified problem reference 1273 16 :=
  (certify_of_runs reference cost 10184 reference_valid reference_size
    (fun x hx => ⟨fuel, (reference_spec x hx).1, (reference_spec x hx).2.1.le,
      (reference_spec x hx).2.2⟩) total_cost.le).rewrite _ _ (by norm_num) (by norm_num)
    (by norm_num)

end BetterBound.Problems.RepairBit
