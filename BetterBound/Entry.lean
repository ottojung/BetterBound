import BetterBound.EveryInput
import BetterBound.Problem

/-!
# What a problem's file says beside its definition

A problem's file `BetterBound/Problems/<Name>.lean` declares, in the namespace of
that name:

* `problem`, the definition;
* `entry`, what cannot be worked out from it;
* `listing`, if a program can be run on every input. Then `EveryInput.lean` in the problem's
  folder has `everyInput`, the lemma that such a proof uses.

It holds no program and no record: both come from submissions. `scripts/problem-facts.lean`
reads all other facts off the definition, so none of them is written twice.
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
  /-- Whether an input can have more than one right answer. The website and
  `scripts/try-program.mjs` call an answer wrong if it is not the starting program's and there can
  be no other. The checker does not read this: `Correct` alone decides. -/
  severalAnswers : Bool
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- An example of an input: the values the program is called with. -/
  sample : List Data

end BetterBound
