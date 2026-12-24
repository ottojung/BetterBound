import BetterBound.Expectations
import BetterBound.Problems.SortFour.Reference

/-!
# Problem `sort-four`: sort four numbers from 0 to 3

* **Input:** four numbers from 0 to 3, two bits each, the lower bit first, in a
  row of 8 bits that register 0 refers to. Every other register holds 0.
* **Correct answer:** register 0 refers to a row of 8 bits holding the four
  numbers in order, smallest first, in the same form.
* **Distribution:** all 256 inputs are equally likely.
* **Size cap:** 10,240 bytes.
* **Reference program:** bubble sort with six compare-and-swap steps
  (`SortFour/Reference.lean`). The kernel runs it on all 256 inputs: it takes
  35,420 steps in all, so its score is 35,420/256 = 8,855/64, about 138.4, which
  is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortFour

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := Fin 256
  init x := init x.val
  Correct x s := Correct x.val s
  dist := PMF.uniformOfFintype (Fin 256)
  sizeCap := 10240

/-- If every run on input `x` halts correctly within `c x` steps, and the costs
add up to at most `total` over all 256 inputs, the program is correct and its
score is at most `total / 256`. With only 256 inputs, `decide +kernel` can
check both by running the program, as the reference program's proof does. -/
theorem certify_of_runs (p : Scheme.Program) (c : Nat → Nat) (total : Nat)
    (hvalid : p.valid = true) (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x, x < 256 → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ c x ∧ Correct x (run p.code f (init x)))
    (ht : ((List.range 256).map c).sum ≤ total) :
    Certified problem p total 256 := by
  refine certify_of_bound problem p (fun x => (c x.val : ℝ≥0∞)) total 256 hvalid hsize trivial
    (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x.val x.isLt
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · change ∑' x : Fin 256, (PMF.uniformOfFintype (Fin 256)) x * (c x.val : ℝ≥0∞) ≤ _
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
    rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
    gcongr
    have hs : ∑ x : Fin 256, c x.val = ((List.range 256).map c).sum := by
      rw [Fin.sum_univ_eq_sum_range c 256, Finset.sum_range, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [← Nat.cast_sum, hs]
    exact_mod_cast ht

/-- The reference program's certificate: its score is at most 35,420/256, which
is 8,855/64 = B₀. -/
theorem reference_certified : Certified problem reference 8855 64 := by
  have h := certify_of_runs reference cost 35420 reference_valid reference_size
    (fun x hx => ⟨fuel, (reference_spec x hx).1, le_of_eq (reference_spec x hx).2.1,
      (reference_spec x hx).2.2⟩) (le_of_eq total_cost)
  refine { h with score := le_trans h.score (le_of_eq ?_) }
  rw [ENNReal.div_eq_div_iff] <;> norm_num

end BetterBound.Problems.SortFour
