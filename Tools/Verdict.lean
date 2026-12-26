import Lean.Data.Json

/-!
# A verdict

What the checker says about a submission. `bb-check` prints it as JSON.
-/

open Lean

namespace BetterBound

/-- A fraction in lowest terms, as text: `12` or `55/2`. In JSON a bound is always text,
because many programs that read JSON round large numbers. -/
def ratText (q : Rat) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

structure Verdict where
  accepted : Bool
  reason : String
  problem : String
  /-- The proved bound, written by `ratText`, or nothing if the submission is turned down. -/
  bound : String := ""
  axioms : List String := []
  heartbeats : Nat := 0
  budget : Nat := 0
  /-- The proof checkers that accepted the submission, in the order they ran. -/
  checkers : List String := []
  /-- The program as a file for an ordinary R5RS Scheme. -/
  r5rs : String := ""

def Verdict.toJson (v : Verdict) : Json :=
  Json.mkObj [
    ("accepted", v.accepted), ("reason", v.reason), ("problem", v.problem), ("bound", v.bound),
    ("axioms", Json.arr (v.axioms.toArray.map Json.str)),
    ("heartbeats", v.heartbeats), ("budget", v.budget),
    ("checkers", Json.arr (v.checkers.toArray.map Json.str)), ("r5rs", v.r5rs)]

end BetterBound
