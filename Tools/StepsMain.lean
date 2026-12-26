import Lean.Data.Json
import Tools.Runner

/-!
# `bb-steps`: what programs answer, and in how many steps

    python3 scripts/cases.py | bb-steps > RESULTS

Reads lines of JSON `{"program": TEXT, "inputs": TEXT}`, where the inputs are what a person
types, such as `3 (vector #t 5)`. To each it adds `"answer"`, as R5RS's `write` prints it or
`"error"`, and `"steps"`, 0 for an error. If the program breaks a rule of the language it adds
`"refused"`, the reason, instead. It leaves out runs that go on too long.

Other interpreters have to come to the same results: the website's (`scripts/site/steps.mjs`)
and ordinary R5RS Schemes (`scripts/test-r5rs.py`). Here `Runner.run`, which the tools use, has to
come to the same results as `eval`, which the proofs are about.

    bb-steps prelude

prints the definitions that such a Scheme needs before a program.
-/

open Lean BetterBound

/-- The answer and the steps as `eval` gives them, for a run that is not long. -/
def official (p : Program) (args : List Data) : Option (Data × Nat) := do
  let (vs, heap) := putAll args []
  let g ← p.getLast?
  guard (vs.length = g.params.length)
  let (v, s) ← eval p 20000 vs g.body ⟨heap, 0⟩
  return (← Data.of s.heap 100 v, s.steps)

def result (program inputs : String) : Except String (Option (List (String × Json))) := do
  match Reader.read program with
  | .error e => return some [("refused", e)]
  | .ok p =>
    let args ← Runner.readInputs 100000 inputs
    let (found, short) ← match Runner.run 10000000 p args with
      | .error .tooLong => return none
      | .error .error => pure (none, true)
      | .ok (v, s) => match s.data v with
        | some d => pure (some (d, s.steps), s.steps + s.calls < 5000)
        | none => return none
    let text : Option (Data × Nat) → String × Nat
      | some (d, n) => (d.written, n)
      | none => ("error", 0)
    if short && text (official p args) != text found then
      throw s!"eval gives {text (official p args)}, and Runner.run gives {text found}"
    return some [("answer", (text found).1), ("steps", (text found).2)]

def main (args : List String) : IO UInt32 := do
  if args == ["prelude"] then IO.print prelude; return 0
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let case := do
      let j ← Json.parse line
      let program ← j.getObjValAs? String "program"
      let inputs ← j.getObjValAs? String "inputs"
      return (← result program inputs).map fun more =>
        Json.mkObj (("program", toJson program) :: ("inputs", toJson inputs) :: more)
    match case with
    | .ok (some j) => IO.println j.compress
    | .ok none => pure ()
    | .error e => IO.eprintln s!"{e}\n{line}"; return 1
  return 0
