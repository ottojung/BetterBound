import Tools.Second

/-! Checks that the second checker really checks: it accepts an honest theorem,
and it rejects a false one that was put into the environment without going
through Lean's kernel, as a bug in Lean's kernel could. Run from the repository
root after `lake build`:

    lake env lean --run scripts/test-second-checker.lean
-/

open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} (loadExts := false)
  let honest := Declaration.thmDecl
    { name := `Test.honest, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  let false_ := Declaration.thmDecl
    { name := `Test.false, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  let .ok k1 := env.toKernelEnv.addDecl {} honest | IO.eprintln "Lean rejected the honest theorem"; return 1
  let .ok k2 := env.toKernelEnv.addDeclWithoutChecking false_ | IO.eprintln "could not add the false theorem"; return 1
  let mut fail := false
  match ← BetterBound.Second.check k1 `Test.honest with
  | .ok s => IO.println s!"ok   honest theorem accepted: {s}"
  | .error e => IO.println s!"FAIL honest theorem rejected: {e}"; fail := true
  match ← BetterBound.Second.check k2 `Test.false with
  | .ok s => IO.println s!"FAIL false theorem accepted: {s}"; fail := true
  | .error e => IO.println s!"ok   false theorem rejected: {e}"
  return if fail then 1 else 0
