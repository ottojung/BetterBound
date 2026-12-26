import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.FewestCoins.Reference

/-!
# Problem `fewest-coins`: how few coins make this amount?

* **Input:** an amount in cents, 0 or more, in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** register 0 holds the smallest number of coins of 1, 5,
  10 and 25 cents that add up to the amount (`Pays`).
* **Distribution:** the amount has mean 1,000: n has probability (1/1,001) ·
  (1,000/1,001)^n.
* **Reference program:** pays with the largest coin that fits, one cent at a
  time (`FewestCoins/Reference.lean`). 25 times its steps are at most `133 n +
  12,000`, so its score is at most 145,000/25 = 5,800, which is the starting
  record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.FewestCoins

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 1000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- The reference program's certificate: its score is at most 5,800 = B₀. -/
theorem reference_certified : Certified problem reference 5800 1 :=
  (sizedBy.certify_quadratic 0 133 12000 (d := 25) (by norm_num) reference_valid reference_size
    trivial (Meets.of (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))).rewrite _ _
    (by norm_num) (by norm_num) (by norm_num)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "fewest-coins"
  title := "How few coins make this amount?"
  summary := "The program takes an amount of n cents, 0 or more, and returns the \
    smallest number of coins that add up to it exactly, with coins of 1, 5, 10 and 25 \
    cents and as many of each as needed. The mean of n is 1,000: n has probability \
    (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := .num 30

theorem oneAnswer : OneAnswer problem :=
  .unique (q := fun x m => Pays m x ∧ ∀ k, Pays k x → m ≤ k)
    (fun _ _ ⟨m, h, h', e⟩ => ⟨m, ⟨h, h'⟩, e⟩)
    fun _ _ _ ⟨hm, h⟩ ⟨hn, h'⟩ => Nat.le_antisymm (h _ hn) (h' _ hm)

end BetterBound.Problems.FewestCoins
