import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Space

/-!
# `bb-steps`: what the machine does with given programs and inputs

    bb-steps CASES.json RESULTS.json

The website runs programs in the browser with its own JavaScript
(`site/js/scheme.js` and `machine.js`). This tool runs the same programs on the
official machine, so that `scripts/site/steps.mjs` can compare the two.

`CASES.json` is a list of `{"program": TEXT, "runs": [{"input": INPUT, "fuel": N}]}`,
where an input is a number written as a string, or a list of 0s and 1s. The
results are in the same order: `{"refused": REASON}` for a text that the reader
turns away, or else `{"bytes": N, "runs": [...]}` with each run's status, steps,
memory and answer.
-/

open Lean BetterBound BetterBound.Scheme

/-- The same state with its registers written out as an array. `setReg` adds a
layer to the register function on every write, and a long run would drown in
them. Registers from `n` on are never written, so they hold 0. -/
def flat (n : Nat) (s : State) : State :=
  let regs := (Array.range n).map s.regs
  { s with regs := fun r => regs.getD r (.num 0) }

/-- `run`, with the registers written out every few instructions. -/
partial def runFlat (p : BetterBound.Program) (n fuel : Nat) (s : State) : State :=
  if fuel = 0 || s.status != .running then s
  else runFlat p n (fuel - 16) (flat n (run p (min fuel 16) s))

def start : Json → Except String State
  | .arr bits => do
    let bs ← bits.toList.mapM fun b => return (← b.getNat?) == 1
    return State.init (fun r => if r = 0 then .vec 0 else .num 0) [bs]
  | j => do
    let some n := (← j.getStr?).toInt? | throw "an input is a number in quotes or a list of bits"
    return State.init (fun r => if r = 0 then .num n else .num 0) []

def answer (s : State) : Json :=
  match s.regs 0 with
  | .num n => .str (toString n)
  | .vec id => .arr ((s.heap.getD id []).map fun b => Json.num (if b then 1 else 0)).toArray

def status : Status → String
  | .running => "running"
  | .halted => "halted"
  | .faulted => "faulted"

def runCase (c : Json) : Except String Json := do
  match Reader.read (← c.getObjValAs? String "program") with
  | .error e => return .mkObj [("refused", .str e)]
  | .ok p =>
    let runs ← (← c.getObjValAs? (Array Json) "runs").mapM fun r => do
      let s := runFlat p.code p.vars.length (← r.getObjValAs? Nat "fuel") (← start (← r.getObjVal? "input"))
      return Json.mkObj [("status", .str (status s.status)), ("steps", s.steps),
        ("memory", memoryOf p.code s), ("answer", answer s)]
    return .mkObj [("bytes", p.code.byteSize), ("runs", .arr runs)]

def main (args : List String) : IO UInt32 := do
  let [cases, results] := args | IO.eprintln "usage: bb-steps CASES.json RESULTS.json"; return 2
  let text ← IO.FS.readFile cases
  match (do (← (← Json.parse text).getArr?).mapM runCase : Except String (Array Json)) with
  | .error e => IO.eprintln e; return 1
  | .ok rs => IO.FS.writeFile results (Json.arr rs).compress; return 0
