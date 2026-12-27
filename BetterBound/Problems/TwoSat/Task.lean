import BetterBound.Data

/-!
# The task of `two-sat`

There are unknowns, each true or false. A statement about them is a whole number: 7 says that
unknown 7 is true, and -7 says that it is false. A condition is a vector of two statements, and
says that at least one of them holds. The program takes a vector of conditions. It returns `#t`
if the unknowns can have values with which every condition holds, and `#f` if not. This file uses
only Lean's core library.
-/

namespace BetterBound.Problems.TwoSat

/-- Two statements, of which at least one should hold. -/
abbrev Condition := Int × Int

/-- Whether a statement holds if unknown `v` has the value `a v`. -/
def Holds (a : Nat → Bool) (s : Int) : Prop := a s.natAbs = decide (0 < s)

def Met (a : Nat → Bool) (c : Condition) : Prop := Holds a c.1 ∨ Holds a c.2

/-- The unknowns can have values with which every condition holds. -/
def Satisfiable (cs : List Condition) : Prop := ∃ a, ∀ c ∈ cs, Met a c

/-- A list of conditions as a value: a vector of vectors of two numbers. -/
def conditionsData (cs : List Condition) : Data :=
  .vec (cs.map fun c => .vec [.int c.1, .int c.2])

def args (cs : List Condition) : List Data := [conditionsData cs]

def Correct (cs : List Condition) (d : Data) : Prop := d.Says (Satisfiable cs)

-- with unknowns 1 and 2 both true
example : Satisfiable [(1, 2), (-1, 2), (1, -2)] := ⟨fun _ => true, by simp [Met, Holds]⟩

-- unknown 1 cannot be both true and false
example : ¬ Satisfiable [(1, 1), (-1, -1)] := by
  rintro ⟨a, h⟩
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp [Met, Holds] at h1 h2; simp [h1] at h2

end BetterBound.Problems.TwoSat
