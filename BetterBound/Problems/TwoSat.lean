import BetterBound.Entry
import BetterBound.Problems.TwoSat.Task

/-!
# Problem `two-sat`: can all conditions be true at once?

* **Distribution:** the number of conditions is m with probability (1/101) · (100/101)^m, 100 on
  average. There are two unknowns for every three conditions, rounded up, and all lists of m
  conditions about them are equally likely. Then about half of the lists can be met.

2-SAT is NL-complete: N. Jones, Y. Lien and W. Laaser, "New problems complete for nondeterministic
log space", 1976. The number of unknowns has no limit here. That it follows from the number of
conditions takes nothing away: writing a condition down again makes room for more unknowns.
-/

namespace BetterBound.Problems.TwoSat

/-- How many unknowns there are with `m` conditions. -/
def unknowns (m : ℕ) : ℕ := (2 * m + 2) / 3

/-- An unknown, and whether the statement says that it is true. -/
abbrev Statement (m : ℕ) := Fin (unknowns m) × Bool

/-- The number that stands for a statement. -/
def number {m : ℕ} (s : Statement m) : ℤ := if s.2 then s.1 + 1 else -(s.1 + 1)

/-- A list of `m` conditions. -/
abbrev Conditions (m : ℕ) := List.Vector (Statement m × Statement m) m

instance : ∀ m, Nonempty (Conditions m)
  | 0 => ⟨.nil⟩
  | m + 1 =>
    let s : Statement (m + 1) := (⟨0, by unfold unknowns; omega⟩, true)
    ⟨.replicate _ (s, s)⟩

def conditions {m : ℕ} (x : Conditions m) : List Condition :=
  x.toList.map fun c => (number c.1, number c.2)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ m, Conditions m
  args x := args (conditions x.2)
  Correct x := Correct (conditions x.2)
  dist := Sized.geomUniform Conditions 100

/-- What the site says about the problem. -/
def entry : Entry where
  id := "two-sat"
  title := "2-SAT: can all conditions be true at once?"
  summary := "The program takes a vector of m conditions about unknowns that are each true or \
    false. The unknowns are numbered from 1 to 2m/3, rounded up. Each condition is a vector of \
    two whole numbers: 7 says that unknown 7 is true, and -7 says that it is false. A condition \
    is met if at least one of its two statements holds. The program returns #t if some choice of \
    the unknowns meets every condition, and #f otherwise. The mean of m is 100: m has probability \
    (1/101) * (100/101)^m, and each statement is about any of the unknowns, true or false, all \
    equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.vec [.ints [1, -2], .ints [2, 2], .ints [-1, 2]]]

end BetterBound.Problems.TwoSat
