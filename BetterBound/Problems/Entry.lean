import BetterBound.EveryInput
import BetterBound.Semantics

/-!
# What a problem's file says beside its definition

A problem's file `BetterBound/Problems/<Name>.lean` declares, in the namespace of
that name:

* `problem`, the definition;
* `reference_certified`, the proof about the reference program, whose bound is the
  starting record;
* `entry`, what Lean cannot work out: the problem's name and its words;
* `oneAnswer`, if every input has only one right answer;
* `everyInput`, if the checker can run a program on every input.

`bb-registry` reads all other facts off these, so none of them is written twice.
-/

namespace BetterBound

/-- A row of bits, written as 0s and 1s. Spaces do not count. -/
def Datum.bits (text : String) : Datum := .row ((text.toList.filter (· != ' ')).map (· == '1'))

/-- What people write about a problem. -/
structure Entry where
  /-- The identifier used in submission paths and addresses, such as `contains-one`. -/
  id : String
  /-- A short title for the website. -/
  title : String
  /-- What the program takes and returns, and how likely each input is. -/
  summary : String
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- An example of an input. -/
  sample : Datum

/-- What a program returned: a number, or the bits of a vector. -/
def returned (s : State) : Option (Int ⊕ List Bool) :=
  match s.regs 0 with
  | .num n => some (.inl n)
  | .vec id => s.heap[id]?.map .inr

/-- Every input of `P` has only one right answer. The website calls an answer wrong
because it differs from a proved program's only where this is proved. -/
def OneAnswer (P : Problem) : Prop :=
  ∀ x s t, P.Correct x s → P.Correct x t → returned s = returned t

/-- The right answer is a certain number. -/
theorem OneAnswer.number {P : Problem} {answer : P.Input → Int}
    (h : ∀ x s, P.Correct x s → s.regs 0 = .num (answer x)) : OneAnswer P := fun x s t hs ht => by
  simp only [returned, h x s hs, h x t ht]

/-- The right answer is 1 for yes and 0 for no. -/
theorem OneAnswer.yesNo {P : Problem} {q : P.Input → Prop}
    (h : ∀ x s, P.Correct x s → Problems.answers (q x) s) : OneAnswer P := fun x s t hs ht => by
  rcases h x s hs with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h x t ht with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first | exact absurd a c | exact absurd c a | simp only [returned, b, d]

/-- The right answer is a certain row of bits. -/
theorem OneAnswer.row {P : Problem} {answer : P.Input → List Bool}
    (h : ∀ x s, P.Correct x s → Problems.answerRow s = some (answer x)) : OneAnswer P := by
  have key : ∀ s bits, Problems.answerRow s = some bits → returned s = some (.inr bits) := by
    intro s bits e
    unfold Problems.answerRow at e
    unfold returned
    split at e <;> simp_all
  exact fun x s t hs ht => (key _ _ (h x s hs)).trans (key _ _ (h x t ht)).symm

/-- The right answer is the one number with a certain property. -/
theorem OneAnswer.unique {P : Problem} {q : P.Input → Nat → Prop}
    (h : ∀ x s, P.Correct x s → ∃ n, q x n ∧ s.regs 0 = .num (n : Int))
    (one : ∀ x m n, q x m → q x n → m = n) : OneAnswer P := fun x s t hs ht => by
  obtain ⟨m, hm, e⟩ := h x s hs
  obtain ⟨n, hn, f⟩ := h x t ht
  simp only [returned, e, f, one x m n hm hn]

end BetterBound
