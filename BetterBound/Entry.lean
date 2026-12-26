import BetterBound.Certify
import BetterBound.Reader

/-!
# What a problem's file says beside its definition

A problem's file `BetterBound/Problems/<Name>.lean` declares, in the namespace of
that name:

* `problem`, the definition;
* `reference_certified`, the proof about the reference program, whose bound is the
  starting record;
* `oneAnswer`, a proof that every input has one right answer, or else `judge`, a program
  that says whether an answer is right, and its proof `judge_right`;
* `entry`, what cannot be worked out from these;
* `listing` and `everyInput`, if a program can be run on every input.

`scripts/problem-facts.lean` reads all other facts off these, so none of them is written twice.
-/

namespace BetterBound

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
  /-- An example of an input: the values the program is called with. -/
  sample : List Data

end BetterBound
