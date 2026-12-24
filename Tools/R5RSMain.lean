import BetterBoundTests.R5RS
import BetterBound.Registry

/-!
# `bb-r5rs`: the comparison cases, written out for an R5RS interpreter

    bb-r5rs OUT-DIR
    bb-r5rs --references OUT-DIR
    bb-r5rs --starting-record

For every case of `BetterBoundTests.R5RS` and every input, writes
`NAME-K.scm`, the prelude, the program and a line that writes its answer, and
`NAME-K.expected`, what an R5RS interpreter must print: the machine's answer, or
`error` where the machine stops with an error. `scripts/test-r5rs.sh` runs them.

With `--references`, writes every problem's reference program as `PROBLEM.scm`,
the file the website offers for download. Every problem has one; the list here
must name exactly the registry's problems. CI checks that `site/programs/` holds
exactly these files.

With `--starting-record`, measures the Collatz reference program's starting
record (`Problems.Collatz.startingRecord`) and fails unless the registry has
exactly that value. The other problems' starting records are proved scores,
which `BetterBoundTests/Registry.lean` checks against the registry.
-/

open BetterBound BetterBound.Scheme BetterBoundTests.R5RS

def bitText (bs : List Bool) : String :=
  "#(" ++ " ".intercalate (bs.map fun b => if b then "1" else "0") ++ ")"

def inputText : Input → String
  | .num n => toString n
  | .bits bs => "(vector" ++ (bs.map fun b => if b then " 1" else " 0").foldl (· ++ ·) "" ++ ")"

def start : Input → State
  | .num n => State.init (fun r => if r = 0 then .num n else .num 0) []
  | .bits bs => State.init (fun r => if r = 0 then .vec 0 else .num 0) [bs]

/-- The machine's answer, as R5RS's `write` prints it. -/
def answer (p : Scheme.Program) (x : Input) : String :=
  let s := run p.code 1000000 (start x)
  match s.status with
  | .halted =>
    match s.regs 0 with
    | .num n => toString n
    | .vec id => bitText (s.heap.getD id [])
  | .faulted => "error"
  | .running => "no answer"

/-- Every problem's reference program. -/
def references : List (String × Scheme.Program) :=
  [("contains-one", Problems.ContainsOne.reference),
   ("sort-bytes", Problems.SortBytes.reference),
   ("sort-bytes-low-memory", Problems.SortBytes.reference),
   ("collatz", Problems.Collatz.reference)]

def main (args : List String) : IO UInt32 := do
  if args == ["--starting-record"] then
    let some info := findProblem? "collatz" | IO.eprintln "no collatz problem"; return 1
    let some b0 := Problems.Collatz.startingRecord
      | IO.eprintln "the Collatz reference program did not answer 1 on every number it was run on"; return 1
    IO.println s!"collatz: measured starting record {b0}, registry {info.b0num}/{info.b0den}"
    return if info.b0num == b0 ∧ info.b0den == 1 then 0 else 1
  if let ["--references", dir] := args then
    if references.map (·.1) != problems.map (·.id) then
      IO.eprintln "the reference programs here must name exactly the registry's problems, in order"
      return 1
    IO.FS.createDirAll dir
    for (id, p) in references do
      let some info := findProblem? id | IO.eprintln s!"unknown problem {id}"; return 1
      IO.FS.writeFile s!"{dir}/{id}.scm" <| p.file [s!"Better Bound, {id}: the problem's reference program.",
        s!"The problem's starting record is {info.b0num} steps on average."]
        info.sampleInput info.sampleAnswer
    return 0
  let [dir] := args | IO.eprintln "usage: bb-r5rs [--references OUT-DIR | --starting-record | OUT-DIR]"; return 2
  IO.FS.createDirAll dir
  for c in cases do
    for h : k in [0:c.inputs.length] do
      let x := c.inputs[k]
      let file := s!"{dir}/{c.name}-{k}"
      IO.FS.writeFile (file ++ ".scm") <|
        c.program.file [c.name] "(vector 0 1 0)" "1" ++ "\n(write (" ++ c.program.name ++ " " ++
          inputText x ++ "))\n(newline)\n"
      let expected := match c.differs.find? (·.1 == k) with
        | some (_, r5rs) => r5rs
        | none => answer c.program x
      IO.FS.writeFile (file ++ ".expected") (expected ++ "\n")
      IO.FS.writeFile (file ++ ".machine") (answer c.program x ++ "\n")
  return 0
