import Tools.Prove
import Tools.Verdict

/-!
# `bb-prove`: the text form of a program that comes without a proof

    bb-prove PROBLEM-ID Submission.scm OUT.json

Runs the program on every input of the problem and, if every answer is right, writes
to OUT.json the certificate that `bb-check` then checks (`Tools.Prove`), in the form
that `bb-export` writes for a Lean file. It says what it found on standard error.

If the program is turned away, it writes nothing and prints the verdict, as `bb-check`
prints it, on standard output, and exits with 3.
-/

open Lean BetterBound

def main (args : List String) : IO UInt32 := do
  let [problemId, file, out] := args
    | IO.eprintln "usage: bb-prove PROBLEM-ID Submission.scm OUT.json"; return 2
  let bytes ← IO.FS.readBinFile file
  let found := match String.fromUTF8? bytes with
    | some text => Prove.prove problemId text
    | none => .error "The file is not plain text (UTF-8)."
  match found with
  | .ok (form, said) =>
    IO.FS.writeFile out form.compress
    IO.eprintln said
    return 0
  | .error reason =>
    IO.println ({ accepted := false, reason, problem := problemId } : Verdict).toJson.compress
    return 3
