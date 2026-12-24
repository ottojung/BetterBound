import Lean.Data.Json
import BetterBound.Ledger
import BetterBound.Registry

/-!
# `bb-ledger`: the trusted recording tool

    bb-ledger apply LEDGER.json VERDICT.json ACCOUNT ID PR COMMIT TIME

Reads a problem's ledger (or starts one at B₀ if the file does not exist) and
the checker's verdict, applies the record rule from `BetterBound.Ledger`, and
prints the new ledger as JSON. It never reads the submission itself.
-/

open Lean BetterBound

namespace BetterBound.LedgerTool

def ratToString (q : Rat) : String :=
  if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"

def ratOfString? (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [n] => n.toInt?.map (fun n => (n : Rat))
  | [n, d] => do
    let n ← n.toInt?
    let d ← d.toNat?
    if d == 0 then none else some (Rat.divInt n d)
  | _ => none

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def getRat (j : Json) (k : String) : Except String Rat := do
  match ratOfString? (← getStr j k) with
  | some q => pure q
  | none => throw s!"bad number in field {k}"

/-- The ledger file: the rule's state plus the history shown on the website. -/
structure File where
  problem : String
  initialRecord : Rat
  ledger : Ledger
  submissions : Array Json

def File.toJson (f : File) : Json :=
  Json.mkObj [
    ("problem", f.problem),
    ("initialRecord", ratToString f.initialRecord),
    ("record", ratToString f.ledger.record),
    ("issued", ratToString f.ledger.issued),
    ("balances", Json.arr (f.ledger.balances.toArray.map fun (a, x) =>
      Json.mkObj [("account", a), ("points", ratToString x)])),
    ("submissions", Json.arr f.submissions)]

def File.ofJson (j : Json) : Except String File := do
  let problem ← getStr j "problem"
  let initialRecord ← getRat j "initialRecord"
  let record ← getRat j "record"
  let bals ← j.getObjValAs? (Array Json) "balances"
  let balances ← bals.toList.mapM fun b => do
    pure (← getStr b "account", ← getRat b "points")
  let submissions ← j.getObjValAs? (Array Json) "submissions"
  return { problem, initialRecord, ledger := { record, balances }, submissions }

def ofE {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def apply (ledgerPath verdictPath : System.FilePath) (account id pr commit time : String) :
    IO Json := do
  let verdict ← ofE <| Json.parse (← IO.FS.readFile verdictPath)
  let accepted ← ofE <| verdict.getObjValAs? Bool "accepted"
  unless accepted do throw (IO.userError "the verdict does not accept the submission")
  let problem ← ofE <| verdict.getObjValAs? String "problem"
  let num ← ofE <| verdict.getObjValAs? Nat "num"
  let den ← ofE <| verdict.getObjValAs? Nat "den"
  if den == 0 then throw (IO.userError "zero denominator")
  let some info := findProblem? problem | throw (IO.userError s!"unknown problem {problem}")
  let file : File ← if ← ledgerPath.pathExists then
      ofE <| (Json.parse (← IO.FS.readFile ledgerPath)).bind File.ofJson
    else
      let b0 := Rat.divInt info.b0num info.b0den
      pure { problem, initialRecord := b0, ledger := Ledger.start b0, submissions := #[] }
  if file.problem != problem then throw (IO.userError "the ledger belongs to another problem")
  let bound := Rat.divInt num den
  let before := file.ledger.record
  let points := file.ledger.award bound
  let ledger := file.ledger.submit account bound
  let entry := Json.mkObj [
    ("id", id), ("account", account), ("bound", ratToString bound),
    ("points", ratToString points), ("recordBefore", ratToString before),
    ("recordAfter", ratToString ledger.record), ("pr", pr),
    ("checkedBy", commit), ("recordedAt", time),
    ("verdict", verdict)]
  return File.toJson { file with ledger, submissions := file.submissions.push entry }

/-- The registry, as the website reads it. -/
def problemsJson : Json :=
  Json.arr <| problems.toArray.map fun p => Json.mkObj [
    ("id", p.id), ("title", p.title), ("summary", p.summary),
    ("problemConst", p.problemConst), ("module", p.module),
    ("initialRecord", ratToString (Rat.divInt p.b0num p.b0den)),
    ("reference", p.reference), ("sizeCap", p.sizeCap), ("budget", p.budget),
    ("holdForReview", p.holdForReview)]

end BetterBound.LedgerTool

def main (args : List String) : IO UInt32 := do
  match args with
  | ["problems"] => IO.println BetterBound.LedgerTool.problemsJson.pretty; return 0
  | ["apply", ledger, verdict, account, id, pr, commit, time] =>
    try
      let j ← BetterBound.LedgerTool.apply ledger verdict account id pr commit time
      IO.println j.pretty
      return 0
    catch e =>
      IO.eprintln s!"bb-ledger: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: bb-ledger apply LEDGER.json VERDICT.json ACCOUNT ID PR COMMIT TIME"
    return 2
