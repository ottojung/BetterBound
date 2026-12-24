import BetterBound.Problems.Inputs

/-!
# The task of `three-sat`

Can these conditions all be true at once? There are 12 unknowns, each true or
false. A condition says that at least one of three statements holds, where each
statement says that one unknown is true, or that it is false. The program takes
a list of conditions and returns 1 if some choice of the 12 unknowns makes every
condition hold, and 0 if none does. This is 3-SAT. This file uses only Lean's
core library.

A statement is 5 bits: the unknown's number, from 0 to 11, in 4 bits, the lower
bit first, then 1 if it says the unknown is true and 0 if it says it is false. A
condition is its three statements, 15 bits. The row the program gets is the
conditions one after another.
-/

namespace BetterBound.Problems.ThreeSat

open BetterBound

/-- The number of unknowns. -/
def unknowns : Nat := 12

/-- A statement: unknown `v` has the value `b`. -/
structure Literal where
  v : Nat
  b : Bool

/-- A condition: at least one of its three statements holds. -/
abbrev Clause := Literal × Literal × Literal

/-- A choice of values for the unknowns: unknown `v` is `a.getD v false`. -/
def Literal.holds (a : List Bool) (l : Literal) : Prop := a.getD l.v false = l.b

def Clause.holds (a : List Bool) (c : Clause) : Prop :=
  c.1.holds a ∨ c.2.1.holds a ∨ c.2.2.holds a

/-- Some choice of the 12 unknowns makes every condition hold. -/
def Satisfiable (cs : List Clause) : Prop :=
  ∃ a : List Bool, a.length = unknowns ∧ ∀ c ∈ cs, c.holds a

def Literal.bits (l : Literal) : List Bool := digits 4 l.v ++ [l.b]

def Clause.bits (c : Clause) : List Bool := c.1.bits ++ c.2.1.bits ++ c.2.2.bits

/-- Every unknown named is one of the 12. -/
def Valid (cs : List Clause) : Prop := ∀ c ∈ cs, c.1.v < 12 ∧ c.2.1.v < 12 ∧ c.2.2.v < 12

/-- Register 0 refers to the conditions' bits, one condition after another. -/
def init (cs : List Clause) : State := rowInit (cs.flatMap Clause.bits)

/-- A final state is correct if register 0 holds 1 when the conditions can all
hold at once, and 0 when they cannot. -/
def Correct (cs : List Clause) (s : State) : Prop := answers (Satisfiable cs) s

-- "x0 or x0 or x0" and "not x0 or not x0 or not x0" cannot both hold.
example : ¬ Satisfiable [(⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩), (⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩)] := by
  rintro ⟨a, -, h⟩
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Clause.holds, Literal.holds, or_self] at h1 h2
  rw [h1] at h2; cases h2

end BetterBound.Problems.ThreeSat
