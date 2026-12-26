import BetterBound.Entry
import BetterBound.Problems.ErdosStraus.Judge
import BetterBound.Problems.ErdosStraus.Takes

/-!
# Problem `erdos-straus`: write 4/n as a sum of three fractions 1/a + 1/b + 1/c

* **Distribution:** numbers have mean about 1,000: n has probability
  (1/1001) · (1000/1001)^(n − 1).
* **Right answers:** an input can have several, so `judge` tells whether one is right
  (`ErdosStraus/Judge.lean`).
* **Reference program:** tries every a and every b, and takes away again and again to see
  whether there is a whole c (`ErdosStraus/Reference.lean`). How much that is in all is worked
  out in `ErdosStraus/Takes.lean`.

The Erdős–Straus conjecture says that there are such numbers for every n of at least 2. Known
identities give them at once for most n, and proving that an identity works is the way to a
fast program.
-/

namespace BetterBound.Problems.ErdosStraus

/-- The problem. Input `x` stands for n = x + 1. -/
noncomputable def problem : Problem where
  Input := ℕ
  args x := args (x + 1)
  Correct x := Correct (x + 1)
  dist := Nats.geom 1000

theorem judge_right : problem.Judges judge :=
  fun x : ℕ => judge_spec (x + 1) (Nat.succ_pos x)

/-- The size of an input, which decides how likely it is. -/
def size (x : problem.Input) : ℕ := x

theorem sizedBy : SizedBy problem size 1000 := sizedBy_nat 1000

/-- 6400 times the program's bound, with a polynomial for each power of the logarithm. -/
def coefficients : List (List ℕ) := [[166400, 747200, 657320, 126200, 71500],
  [51200, 230400, 254840, 101984, 42130], [0, 0, 17920, 24612, 6160], [0, 0, 0, 1568]]

theorem bound (n : ℕ) (hn : 0 < n) :
    6400 * (cost n + 2 * (largest n).log2 + 14) ≤ Lists.logsAt coefficients n n.log2 := by
  have h1 := allTries_le hn
  have h2 := allTakes_le hn
  have h3 : (largest n).log2 ≤ 4 * n.log2 + 6 := by
    have h4 : largest n < 2 ^ (4 * n.log2 + 7) := by
      have := Nat.pow_lt_pow_left n.lt_log2_self (show 4 ≠ 0 by norm_num)
      calc 8 * n ^ 4 < 8 * (2 ^ (n.log2 + 1)) ^ 4 := by omega
        _ = _ := by rw [← pow_mul]; ring
    have h5 : largest n ≠ 0 := by unfold largest; positivity
    exact Nat.le_of_lt_succ ((Nat.log2_lt h5).mpr h4)
  rw [cost]
  generalize (largest n).log2 = l at *
  generalize sumFrom (triesAt n) 1 n = s at *
  generalize sumFrom (takesAt n) 1 n = t at *
  calc _ = 6400 * s * perTry l + 6400 * t * perTake l + 6400 * (n * perA l + 2 * l + 14) := by ring
    _ ≤ _ := by
      have h6 : perTry l ≤ perTry (4 * n.log2 + 6) := by unfold perTry; omega
      have h7 : perTake l ≤ perTake (4 * n.log2 + 6) := by unfold perTake; omega
      have h8 : 6400 * (n * perA l + 2 * l + 14) ≤
          6400 * (n * perA (4 * n.log2 + 6) + 2 * (4 * n.log2 + 6) + 14) := by
        have : perA l ≤ perA (4 * n.log2 + 6) := by unfold perA; omega
        gcongr
      refine (add_le_add (add_le_add (Nat.mul_le_mul h1 h6) (Nat.mul_le_mul h2 h7)) h8).trans
        (le_of_eq ?_)
      simp only [perTry, perTake, perA, coefficients, Lists.logsAt, Lists.polyAt]; ring

/-- The reference program takes at most 5,691,991,185,979,237 steps on average. -/
theorem reference_certified : Certified problem reference 5691991185979237 1 :=
  sizedBy.certify_logs 6400 (coefficients.map Lists.succP) 1 1 12 (by decide +kernel)
    (by decide +kernel) trivial
    (fun x : ℕ => (spec (x + 1) (Nat.succ_pos x)).mono fun _ _ ⟨h1, h2⟩ => ⟨h1, by
      rw [Lists.logsAt_succP, one_mul]
      exact le_trans (Nat.mul_le_mul_left 6400 h2) (bound (x + 1) (Nat.succ_pos x))⟩)
    (by decide +kernel)

/-- What the site says about the problem. -/
def entry : Entry where
  id := "erdos-straus"
  title := "Write 4/n as 1/a + 1/b + 1/c"
  summary := "The program takes a whole number n of at least 1. It returns (vector a b c), \
    where a, b and c are whole numbers of at least 1 with 4/n = 1/a + 1/b + 1/c. If there are \
    none, as for n = 1, it returns (vector). Numbers have mean about 1,000: n has probability \
    (1/1001) * (1000/1001)^(n - 1)."
  budget := 2000000
  sample := [.int 5]

end BetterBound.Problems.ErdosStraus
