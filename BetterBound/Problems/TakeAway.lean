import BetterBound.Problems.Entry
import BetterBound.Problems.Certify
import BetterBound.Problems.TakeAway.Reference

/-!
# Problem `take-away`: can the first player win?

* **Input:** the number of stones, 0 or more, in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if the player who moves first can
  always win, when a move takes 1, 3 or 4 stones and the last stone wins
  (`Wins`), and 0 if not.
* **Distribution:** the number of stones has mean 1,000: n has probability
  (1/1,001) · (1,000/1,001)^n.
* **Reference program:** works out who wins for every smaller pile first
  (`TakeAway/Reference.lean`). It takes at most `14 n + 9` steps, so its score
  is at most 14,009, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.TakeAway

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

/-- The reference program's certificate: its score is at most 14,009 = B₀. -/
theorem reference_certified : Certified problem reference 14009 1 :=
  sizedBy.certify_quadratic 0 14 9 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))

/-- What the site says about the problem. -/
def entry : Entry where
  id := "take-away"
  title := "Can the first player win?"
  summary := "Two players take turns to take 1, 3 or 4 stones from a pile, and \
    whoever takes the last stone wins. The program takes the number of stones n, 0 or \
    more, and returns 1 if the player who moves first can always win, and 0 otherwise. \
    With no stones the first player has already lost. The mean of n is 1,000: n has \
    probability (1/1001) * (1000/1001)^n."
  budget := 2000000
  sample := .num 7

theorem oneAnswer : OneAnswer problem := .yesNo fun _ _ h => h

end BetterBound.Problems.TakeAway
