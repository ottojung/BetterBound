import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.TwinPrimes.Reference

/-!
# Problem `twin-primes-between-squares`: are there twin primes between these two squares?

* **Input:** a whole number n, 0 or more, in register 0. Every other register
  holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if there are primes p and p + 2 with
  n · n < p and p + 2 < (n + 1) · (n + 1) (`Twins`), and 0 if not.
* **Distribution:** n has mean 1,000,000,000: n has probability (1/1,000,000,001) ·
  (1,000,000,000/1,000,000,001)^n. With a mean of 100,000 a proof could list a pair
  of primes for every likely n and check them all at once.
* **Reference program:** tests every number between the squares for divisors
  from 2 to n, and looks for two primes that are 2 apart
  (`TwinPrimes/Reference.lean`). It takes at most `14 n⁴ + 14 n³ + 13 n + 20`
  steps. A cost of at most n^d has mean at most d! · 1,000,000,001^d, so its score
  is at most 336,000,001,428,000,002,268,000,001,609,000,000,453, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.TwinPrimes

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000000000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000000000 := sizedBy_nat 1000000000

/-- The bound on the reference program's steps, written out in powers of n. -/
theorem steps_le (n : ℕ) :
    ((7 * (n * n + 2 * n) + 10) * (n - 1) + 14) * (2 * n) + (4 * n + 5) * n + 20 ≤
      Lists.polyAt [20, 13, 0, 14, 14] n := by
  simp only [Lists.polyAt, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  rcases n with _ | n
  · norm_num
  · simp only [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (n * n)]

/-- The reference program's certificate. -/
theorem reference_certified : Certified problem reference 336000001428000002268000001609000000453 1 :=
  sizedBy.certify_poly [20, 13, 0, 14, 14] reference_valid reference_size trivial
    (Meets.one (fun x : ℕ => reference_spec x) fun x : ℕ => steps_le x)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "twin-primes-between-squares"
  title := "Are there twin primes between these squares?"
  summary := "Two prime numbers are twins if one is 2 more than the other, such as 11 \
    and 13. The program takes a whole number n, 0 or more, and returns 1 if there are \
    primes p and p + 2 with n * n < p and p + 2 < (n + 1) * (n + 1), and 0 otherwise. \
    Nobody knows whether the answer is 1 for every n above 122. The mean of n is \
    1,000,000,000: n has probability (1/1000000001) * (1000000000/1000000001)^n."
  budget := 2000000
  sample := .num 3

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.TwinPrimes
