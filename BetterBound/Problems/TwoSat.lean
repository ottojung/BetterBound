import BetterBound.Entry
import BetterBound.Problems.TwoSat.Task

/-!
# Problem `two-sat`: can this expression be true?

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
  title := "2-SAT: can this expression be true?"
  summary := "The program takes a Boolean expression as a vector of m clauses, joined by 'and'. Its \
    variables are numbered from 1 to 2m/3, rounded up. Each clause is a vector of two whole \
    numbers, joined by 'or': 7 stands for variable 7, and -7 for 'not variable 7'. The program \
    returns #t if the variables can be set to true or false so that every clause is true, and #f \
    otherwise. The mean of m is 100: m has probability (1/101) * (100/101)^m, and each number is \
    about any of the variables, with or without 'not', all equally likely."
  severalAnswers := false
  budget := 2000000
  sample := [.vec [.ints [1, -2], .ints [2, 2], .ints [-1, 2]]]

end BetterBound.Problems.TwoSat
