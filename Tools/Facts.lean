import Lean.Data.Json
import Tools.Runner

/-!
# What the tools know about a problem

`scripts/problem-facts.lean` reads the facts off a problem's definition and writes them to
`site/problems.json`. The checker reads the entry of the one problem that it is asked about.
-/

open Lean

namespace BetterBound

/-- What the checker needs to know about one problem. -/
structure ProblemInfo where
  /-- The full name of the module that defines it. Its `Problem` is `problem` there. -/
  module : String
  /-- The most words a program may have. -/
  maxSize : Nat
  /-- The proof-checking budget, in thousands of kernel heartbeats. -/
  budget : Nat
  /-- An example of an input. -/
  sample : List Data

namespace Facts

def file : System.FilePath := "site" / "problems.json"

def read (j : Json) : Except String ProblemInfo := do
  return {
    module := ← j.getObjValAs? String "module"
    maxSize := ← j.getObjValAs? Nat "maxSize"
    budget := ← j.getObjValAs? Nat "budget"
    sample := ← Runner.readInputs 1000000 (← j.getObjValAs? String "sample") }

/-- Look up a problem by its identifier. -/
def find? (id : String) : IO (Option ProblemInfo) := do
  let all ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let some j := (← IO.ofExcept all.getArr?).find? fun j => (j.getObjValAs? String "id").toOption == some id
    | return none
  return some (← IO.ofExcept (read j))

end Facts

end BetterBound
