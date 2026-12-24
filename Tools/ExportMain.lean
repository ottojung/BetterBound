import Lean
import Tools.Export

/-!
# `bb-export`: write a compiled submission in text form

    lake env .lake/build/bin/bb-export SUBMISSION.olean OUT.json

The Compile job runs this after compiling the submission. Its output is not trusted: the
checker reads it as text and sends every declaration to the kernel.
-/

open Lean

def main (args : List String) : IO UInt32 := do
  match args with
  | [olean, out] =>
    let (mod, _region) ← readModuleData olean
    if mod.isModule then
      IO.eprintln "submissions must not use the module system"
      return 1
    match BetterBound.Export.toText (mod.imports.map (·.module)) mod.constants with
    | .ok j => IO.FS.writeFile out j.compress; return 0
    | .error e => IO.eprintln e; return 1
  | _ =>
    IO.eprintln "usage: bb-export SUBMISSION.olean OUT.json"
    return 2
