import BetterBound.Entry
import BetterBound.Problems.Goldbach.Reference
import BetterBound.Problems.Prime.Takes

/-!
# Problem `goldbach`: is every even number up to m the sum of two primes?

* **Distribution:** numbers have mean a million million: m has probability
  (1/(10¹² + 1)) · (10¹²/(10¹² + 1))^m. Numbers this large keep any range that a proof can
  check inside its budget to a tiny share of the inputs: even a check of every even number up
  to a thousand million, far more than the budget allows, covers about 0.1% of them.
* **Reference program:** for each even number, tries every split into two numbers and tests
  both as the reference program for `prime` does (`Goldbach/Reference.lean`).

Goldbach's conjecture says that the answer is always `#t`, but nobody has proved it. A proof
would let a program answer `#t` at once.
-/

namespace BetterBound.Problems.Goldbach

open BetterBound.Problems.Prime (cost cost_le)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := ℕ
  args := args
  Correct := Correct
  dist := Nats.geom 1000000000000

theorem oneAnswer : problem.OneAnswer := fun _ _ _ => Data.Says.unique

/-- The size of an input, which decides how likely it is. -/
def size (m : problem.Input) : ℕ := m

theorem sizedBy : SizedBy problem size 1000000000000 := sizedBy_nat 1000000000000

/-- What testing two numbers with sum at most `m` costs at most. -/
def testCost (m : ℕ) : ℕ := m * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) / 10

theorem cost_add_le (m p q : ℕ) (h : p + q ≤ m) : cost p + cost q ≤ testCost m := by
  have hp := cost_le (log2_mono (show p ≤ m + 2 by omega))
  have hq := cost_le (log2_mono (show q ≤ m + 2 by omega))
  rw [testCost, Nat.le_div_iff_mul_le (by norm_num)]
  calc (cost p + cost q) * 10 = 10 * cost p + 10 * cost q := by ring
    _ ≤ (p + q) * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) := by rw [Nat.add_mul]; gcongr
    _ ≤ _ := by gcongr

/-- Twenty times the program's bound, with a polynomial for each power of the logarithm. -/
theorem bound (m : ℕ) : 20 * (m / 2 * perEven m (testCost m) + (m + 2).log2 + 6) ≤
    Lists.logsAt [[120, 190, 410, 270], [20, 30, 20, 114], [0, 0, 0, 14]] m
      (1 * m + 2).log2 := by
  simp only [Lists.logsAt, Lists.polyAt, one_mul, add_zero, mul_zero, zero_add,
    perEven, perPair]
  have h1 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have h2 : 10 * testCost m ≤ m * (270 + (m + 2).log2 * (114 + (m + 2).log2 * 14)) :=
    Nat.mul_div_le _ 10
  generalize (m + 2).log2 = l at *
  generalize testCost m = T at *
  calc _ = 2 * (m / 2) * (m * (10 * T) + m * (410 + 20 * l) + 190 + 30 * l) + 20 * l + 120 := by
        ring
    _ ≤ m * (m * (m * (270 + l * (114 + l * 14))) + m * (410 + 20 * l) + 190 + 30 * l) + 20 * l +
        120 := by gcongr
    _ = _ := by ring

/-- The reference program takes at most about 9 · 10³⁹ steps on average. -/
theorem reference_certified :
    Certified problem reference 8859760670084051382054705755828454731622 1 :=
  sizedBy.certify_logs 20 [[120, 190, 410, 270], [20, 30, 20, 114], [0, 0, 0, 14]] 1 2 41
    (by decide +kernel) (by decide +kernel) trivial
    (fun m => (spec m (testCost m) (cost_add_le m)).mono fun _ _ ⟨h1, h2⟩ =>
      ⟨h1, le_trans (Nat.mul_le_mul_left 20 h2) (bound m)⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "goldbach"
  title := "Is every even number up to m a sum of two primes?"
  summary := "The program takes a whole number m, 0 or more. It returns #t if every even \
    number from 4 to m is the sum of two primes, and #f if one is not. Numbers have mean a \
    million million: m has probability (1/(10^12 + 1)) * (10^12/(10^12 + 1))^m. Goldbach's \
    conjecture says that the answer is always #t, but nobody has proved it."
  budget := 2000000
  sample := [.int 20]

end BetterBound.Problems.Goldbach
