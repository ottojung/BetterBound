import Lean

/-!
# A verdict

What the checker says about a submission. `bb-check` prints it as JSON, and so does
`bb-prove` when it turns away a program that came without a proof.
-/

open Lean

namespace BetterBound

structure Verdict where
  accepted : Bool
  reason : String
  problem : String
  num : Nat := 0
  den : Nat := 1
  axioms : List String := []
  heartbeats : Nat := 0
  budget : Nat := 0
  /-- The certified program as a file for an ordinary R5RS Scheme. -/
  r5rs : Option String := none
  /-- The proof checkers that accepted the submission, in the order they ran. -/
  checkers : List String := []

def Verdict.toJson (v : Verdict) : Json :=
  Json.mkObj [
    ("accepted", v.accepted), ("reason", v.reason), ("problem", v.problem),
    ("num", v.num), ("den", v.den), ("axioms", Json.arr (v.axioms.toArray.map Json.str)),
    ("heartbeats", v.heartbeats), ("budget", v.budget),
    ("checkers", Json.arr (v.checkers.toArray.map Json.str))] |>.mergeObj
    (match v.r5rs with | some t => Json.mkObj [("r5rs", t)] | none => Json.mkObj [])

end BetterBound
