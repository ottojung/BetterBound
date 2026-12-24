import BetterBound.Expectations
import BetterBound.Problems.Goldbach.Reference

/-!
# Problem `goldbach`: split an even number into two primes

* **Input:** an even number n of at least 4, in register 0. Every other
  register holds 0, and there are no vectors. Input `x` stands for n = 2x + 4.
* **Correct answer:** register 0 holds a prime p such that n − p is prime too,
  or 0 if there is none.
* **Distribution:** numbers are about 1,000 on average: x has probability
  (1/501) · (500/501)^x.
* **Size cap:** 10,240 bytes.
* **Reference program:** tries p = 2, 3, 4, … in turn and tests p and n − p by
  trial division, stopping at the first split (`Goldbach/Reference.lean`). It
  takes at most `96 x³ + 632 x² + 1416 x + 1086` steps. A cost of at most x^d
  has mean at most d! · 501^d, so its score is at most 72,750,840,342, which is
  the starting record B₀.

Goldbach's conjecture says that every even number from 4 on has such a split,
so the answer is never 0; nobody has proved it. A program still has to find the
split, and proofs about where splits are found are the way to a fast program.
-/

open scoped ENNReal

namespace BetterBound.Problems.Goldbach

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 500
  sizeCap := 10240

/-- If every run halts correctly within the polynomial `cs` of x (lowest
coefficient first), the program is correct and its score is at most
`Lists.polyMean 500 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x, ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ Lists.polyAt cs x ∧ Correct x (run p.code f (init x))) :
    Certified problem p (Lists.polyMean 500 cs) 1 := by
  refine certify_of_bound problem p (fun x => (Lists.polyAt cs x : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun x => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h x
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Nats.expect_poly_le 500 _ cs (fun _ => le_rfl)

/-- The reference program's certificate: its score is at most
72,750,840,342 = B₀. -/
theorem reference_certified : Certified problem reference 72750840342 1 :=
  certify_of_poly reference [1086, 1416, 632, 96] reference_valid reference_size fun x => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec x
    refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
    simp [Lists.polyAt, List.range_succ]
    ring

end BetterBound.Problems.Goldbach
