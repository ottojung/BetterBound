import Lean

/-!
# The second checker

After Lean's own kernel has accepted a submission, `bb-check` hands the same
declarations to a second, separately written kernel: con-ron, a Rust port of
con-leche, the verified Lean kernel. It ships in the bin folder of every Lean
toolchain from 4.35 on, so it is pinned by `lean-toolchain` like everything else
(`$id-3569953765213771`).

The declarations go to con-ron in lean4export's text format. To make that file,
the kernel environment that Lean accepted is written as a module of its own,
`BetterBoundChecked`, in a fresh temporary folder, and `leanexport` (also in the
toolchain) writes the certificate together with everything it mentions. Nothing
here comes from the submission's own compiled files: the module is written from
the environment the trusted replay built.
-/

open Lean

namespace BetterBound.Second

/-- The name of the second checker, as the verdict reports it. -/
def checkerName : String := s!"con-ron (shipped with Lean {Lean.versionString})"

/-- The name of the first checker, as the verdict reports it. -/
def leanName : String := s!"Lean {Lean.versionString} kernel"

/-- The last few lines of a program's output, for a rejection message. -/
def tail (s : String) : String :=
  let ls := (s.splitOn "\n").filter (· ≠ "")
  "\n".intercalate (ls.drop (ls.length - 5))

/-- Check `root` and everything it mentions in `kenv` with con-ron.
Returns con-ron's summary line, or why it did not accept. -/
def check (kenv : Kernel.Environment) (root : Name) : IO (Except String String) := do
  let bin := (← findSysroot) / "bin"
  let dir ← IO.FS.createTempDir
  try
    let modName := `BetterBoundChecked
    let env := (Environment.ofKernelEnv kenv).setMainModule modName
    writeModule env (dir / "BetterBoundChecked.olean")
    let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
    let path := (← IO.getEnv "PATH").getD ""
    let exp ← IO.Process.output {
      cmd := (bin / "leanexport").toString
      args := #[modName.toString, "--", root.toString]
      env := #[("LEAN_PATH", some s!"{dir}:{leanPath}"), ("PATH", some s!"{bin}:{path}")] }
    if exp.exitCode != 0 then
      return .error s!"the declarations could not be written for the second checker: {tail exp.stderr}"
    let file := dir / "checked.ndjson"
    IO.FS.writeFile file exp.stdout
    let out ← IO.Process.output {
      cmd := (bin / "con-ron").toString
      args := #["--verified", file.toString] }
    let said := tail (out.stdout ++ "\n" ++ out.stderr)
    match out.exitCode with
    | 0 => return .ok said
    | 1 => return .error s!"the second checker, {checkerName}, rejected the submission: {said}"
    | _ => return .error s!"the second checker, {checkerName}, could not check the submission: {said}"
  finally
    IO.FS.removeDirAll dir

end BetterBound.Second
