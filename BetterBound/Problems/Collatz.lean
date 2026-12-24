import BetterBound.Distributions
import BetterBound.Problems.Collatz.Task

/-!
# Problem `collatz`: does a number reach 1?

* **Input:** a whole number n of at least 1, held in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** the machine halts with register 0 holding 1 if repeating
  "halve n if it is even, otherwise replace it with 3n + 1" reaches 1, and 0 if
  it never does.
* **Distribution:** n has probability 1/2^n: half of all inputs are 1, a quarter
  are 2, and so on.
* **Size cap:** 10,240 bytes.
* **No reference program.** A program proved correct on every number settles
  which numbers reach 1, and that is the open Collatz conjecture
  (`Collatz/Task.lean`). So the problem declares its starting record B₀ = 68
  instead of taking it from a program. 68 is what the plain program that follows
  the sequence step by step, counting with `+ 1` and `- 1`, takes on average:
  run on every number below 80, which covers all but 2⁻⁷⁹ of the probability.
  Nobody can certify that program, because proving that it stops is the
  conjecture itself. If the conjecture holds, `alwaysOne` is correct and scores
  3 (`certified_of_conjecture`).
-/

open scoped ENNReal

namespace BetterBound.Problems.Collatz

open BetterBound

/-- n = x + 1 has probability 1/2^n. -/
noncomputable def dist : PMF ℕ :=
  ⟨fun x => 2⁻¹ ^ (x + 1), by
    have := ENNReal.summable.hasSum (f := fun x : ℕ => (2⁻¹ : ℝ≥0∞) ^ (x + 1))
    rwa [BitStrings.tsum_inv_two_pow_succ] at this⟩

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := dist
  sizeCap := 10240

/-- `alwaysOne` is correct on every input exactly when the conjecture holds. -/
theorem alwaysOne_allCorrect_iff : problem.AllCorrect alwaysOne.code ↔ Conjecture := by
  change (∀ x : ℕ, ∃ s, final alwaysOne.code (init x) = some s ∧ Correct x s) ↔ Conjecture
  constructor
  · intro h n hn
    obtain ⟨s, hs, hc⟩ := h (n - 1)
    obtain ⟨f, hh, -, h0⟩ := alwaysOne_run (n - 1)
    rw [final_eq hh] at hs
    cases hs
    have := (alwaysOne_correct_iff (n - 1) _ h0).mp hc
    rwa [show n - 1 + 1 = n by omega] at this
  · intro h x
    obtain ⟨f, hh, -, h0⟩ := alwaysOne_run x
    exact ⟨_, final_eq hh, (alwaysOne_correct_iff x _ h0).mpr (h (x + 1) (by omega))⟩

/-- If the conjecture holds, `alwaysOne` is certified at 3 steps. -/
theorem certified_of_conjecture (h : Conjecture) : Certified problem alwaysOne 3 1 where
  valid := by decide +kernel
  size := by decide +kernel
  correct := alwaysOne_allCorrect_iff.mpr h
  behaves := trivial
  score := by
    rw [Nat.cast_one, div_one]
    refine le_trans (Problem.score_le_of_time_le problem alwaysOne.code (fun _ => 3) ?_) ?_
    · intro x
      obtain ⟨f, hh, hs, -⟩ := alwaysOne_run x
      have ht : time alwaysOne.code (init x) = (run alwaysOne.code f (init x)).steps :=
        time_eq hh
      change time alwaysOne.code (init x) ≤ 3
      rw [ht, hs]
      norm_num
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      norm_num

end BetterBound.Problems.Collatz
