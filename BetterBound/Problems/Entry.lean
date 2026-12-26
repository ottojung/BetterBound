import BetterBound.EveryInput

/-!
# What a problem's file says beside its definition

A problem's file `BetterBound/Problems/<Name>.lean` declares, in the namespace of
that name:

* `problem`, the definition;
* `reference_certified`, the proof about the reference program, whose bound is the
  starting record;
* `entry`, what cannot be worked out from these two;
* `listing` and `everyInput`, if the checker can run a program on every input.

`scripts/problem-facts.lean` reads all other facts off these, so none of them is written twice.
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
  /-- Whether every input has only one right answer. Only then does the website call an
  answer wrong because a proved program gives another one. -/
  oneAnswer : Bool
  /-- The operations that the problem's requirement rules out, for the website. -/
  forbids : List String

end BetterBound
