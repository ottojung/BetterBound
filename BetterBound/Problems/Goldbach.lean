import BetterBound.Problems.Entry
import BetterBound.Expectations
import BetterBound.Problems.Goldbach.Reference

/-!
# Problem `goldbach`: is every even number up to m the sum of two primes?

* **Input:** a whole number m, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if every even number from 4 to m is
  the sum of two primes, and 0 if one is not.
* **Distribution:** numbers have mean a million million: m has probability
  (1/(10¹² + 1)) · (10¹²/(10¹² + 1))^m. Numbers this large keep any range that a
  proof can check inside its budget to a tiny share of the inputs: even a check
  of every even number up to a thousand million, far more than the budget
  allows, covers about 0.1% of them.
* **Reference program:** for each even number, tries every split into two
  numbers and tests both by trial division (`Goldbach/Reference.lean`). It takes
  at most `12 m⁴ + 14 m³ + 20 m² + 10 m + 26` steps. A cost of at most m^d has
  mean at most d! · (10¹² + 1)^d, so its score is at most
  288,000,000,001,236,000,000,002,020,000,000,001,494,000,000,000,448, which is the
  starting record B₀.

Goldbach's conjecture says that the answer is always 1, but nobody has proved
it. A proof would let a program answer 1 at once.
-/

open scoped ENNReal

namespace BetterBound.Problems.Goldbach

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000000000000
  sizeCap := 10240

/-- If every run halts correctly within the polynomial `cs` of m (lowest
coefficient first), the program is correct and its score is at most
`Lists.polyMean 1000000000000 cs`. -/
theorem certify_of_poly (p : Scheme.Program) (cs : List ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ m, ∃ f, (run p.code f (init m)).status = .halted ∧
      (run p.code f (init m)).steps ≤ Lists.polyAt cs m ∧ Correct m (run p.code f (init m))) :
    Certified problem p (Lists.polyMean 1000000000000 cs) 1 := by
  refine certify_of_bound problem p (fun m => (Lists.polyAt cs m : ℝ≥0∞)) _ 1
    hvalid hsize trivial (fun m => ?_) ?_
  · obtain ⟨f, hh, hs, hc⟩ := h m
    exact ⟨f, hh, by exact_mod_cast hs, hc⟩
  · rw [Nat.cast_one, div_one]
    exact Nats.expect_poly_le 1000000000000 _ cs (fun _ => le_rfl)

/-- If Goldbach's conjecture holds, a program that answers 1 at once is
correct on every input. -/
theorem correct_of_conjecture (h : Conjecture) (m : ℕ) (s : State) (h1 : s.regs 0 = .num 1) :
    Correct m s := Or.inl ⟨h m, h1⟩

/-- The reference program's certificate. -/
theorem reference_certified :
    Certified problem reference 288000000001236000000002020000000001494000000000448 1 :=
  certify_of_poly reference [26, 10, 20, 14, 12] reference_valid reference_size fun m => by
    obtain ⟨f, hh, hs, hc⟩ := reference_spec m
    refine ⟨f, hh, le_trans hs (le_of_eq ?_), hc⟩
    simp [Lists.polyAt, List.range_succ]
    ring

/-- What the site says about the problem. -/
def entry : Entry where
  id := "goldbach"
  title := "Is every even number up to m a sum of two primes?"
  summary := "The program takes a whole number m, 0 or more, and returns 1 if every \
    even number from 4 to m is the sum of two primes, and 0 if one is not. \
    Numbers have mean a million million: m has probability (1/(10^12 + 1)) * \
    (10^12/(10^12 + 1))^m. Goldbach's conjecture says that the answer is \
    always 1, but nobody has proved it."
  budget := 2000000
  sample := .num 20

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.Goldbach
