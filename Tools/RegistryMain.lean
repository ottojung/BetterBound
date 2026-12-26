import BetterBound.ProblemInfo
import BetterBound.Problems.Entry
import BetterBound.SchemeSyntax

/-!
# `bb-registry`: everything the tools and the site know about the problems

    lake env .lake/build/bin/bb-registry [DIR]

A problem's own files say everything about it once (`BetterBound.Problems.Entry`). This
tool goes through the problems that `BetterBound/Problems.lean` imports, in that order,
reads the facts off their definitions and theorems, and writes, under DIR or here:

* `BetterBound/Registry.lean`, for the checker and the recording tool;
* `BetterBound/Listings.lean`, the problems whose every input `bb-prove` can run;
* `site/problems.json`, for the site, the workflows and the scripts;
* `site/programs/<id>.scm`, the reference programs as R5RS files;
* `test-submissions/<id>/reference/`, the submission that only repeats the starting
  record, which people can start from and CI checks.

Run it after a change to a problem, then `lake build`. CI runs it again and fails if
anything comes out differently, and `BetterBoundTests.Registry` has the kernel confirm the
facts that decide about records.
-/

open Lean Meta

namespace BetterBound.RegistryTool

/-- One problem, with what was read off its definition. -/
structure Found where
  entry : Entry
  info : ProblemInfo
  /-- The name of the reference program, and the program. -/
  referenceName : Name
  reference : Scheme.Program
  /-- The operations that no program for the problem may use. -/
  forbids : List String
  oneAnswer : Bool
  /-- The problem's list of all inputs, and the module it is in. -/
  listing? : Option (Name × Name)

def inputText : Datum → String
  | .num n => toString n
  | .row bits => "(vector" ++ String.join (bits.map fun b => if b then " 1" else " 0") ++ ")"

/-- What the reference program prints for an input, as R5RS's `write` prints it. The
registers are written out every few instructions, because the machine keeps them as a
function that remembers every change. -/
partial def answerText (p : Scheme.Program) (x : Datum) : Except String String :=
  go x.init
where
  go (s : State) : Except String String :=
    match s.status with
    | .running =>
      let s := run p.code 16 s
      let regs := (Array.range p.vars.length).map s.regs
      go { s with regs := fun r => regs.getD r (.num 0) }
    | .faulted => .error "the reference program stops with an error on the sample"
    | .halted => .ok <| match s.regs 0 with
      | .num n => toString n
      | .vec id => "#(" ++ " ".intercalate ((s.heap.getD id []).map fun b => if b then "1" else "0") ++ ")"

/-- The operations that a problem can forbid, each with an instruction that does it. -/
def operations : List (String × Expr) :=
  let two (c : Name) := mkApp2 (mkConst c) (mkNatLit 0) (mkNatLit 0)
  let three (c : Name) := mkApp3 (mkConst c) (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  [("make-vector", two ``Instr.mkvec), ("vector-ref", three ``Instr.read),
   ("vector-set!", three ``Instr.write), ("vector-length", two ``Instr.len),
   ("vector->number", two ``Instr.toNum), ("number->vector", two ``Instr.toBits)]

/-- Whether the problem turns away the program that is only this instruction. That can be
seen where its requirement is a test that Lean can compute. A limit on memory is not. -/
def forbidden (problem instruction : Expr) : MetaM Bool := do
  let program ← mkListLit (mkConst ``Instr) [instruction]
  let some (_, passes, _) := (← whnf (mkApp2 (mkConst ``Problem.Behaves) problem program)).eq?
    | return false
  return (← whnf passes).isConstOf ``Bool.false

def natOf (what : Name) (e : Expr) : MetaM Nat := do
  match ← whnf e with
  | .lit (.natVal n) => return n
  | .const ``Nat.zero _ => return 0
  | e => throwError "{what} is not a plain number: {e}"

/-- The theorem `name`, if there is one, and whether it states `type`. -/
def states (name : Name) (type : Expr) : MetaM Bool := do
  let some (.thmInfo t) := (← getEnv).find? name | return false
  unless ← isDefEq t.type type do throwError "{name} states something else than {type}"
  return true

unsafe def find (module : Name) : MetaM Found := do
  let env ← getEnv
  let opts ← getOptions
  let problem := mkConst (module ++ `problem)
  let entry ← ofExcept <| env.evalConstCheck Entry opts ``Entry (module ++ `entry)
  let certified := module ++ `reference_certified
  let some (.thmInfo t) := env.find? certified | throwError "there is no theorem {certified}"
  let args := t.type.getAppArgs
  unless t.type.isAppOfArity ``Certified 4 && args[0]! == problem && args[1]!.isConst do
    throwError "{certified} must state `Certified problem PROGRAM NUM DEN`"
  let referenceName := args[1]!.constName!
  let reference ← ofExcept <| env.evalConstCheck Scheme.Program opts ``Scheme.Program referenceName
  let listing := module ++ `listing
  let covered := (env.find? (module ++ `everyInput)).isSome
  let count := mkApp (mkConst ``Listing.count) (mkConst listing)
  let info : ProblemInfo := {
    id := entry.id
    problemConst := toString (module ++ `problem)
    module := toString module
    b0num := ← natOf certified args[2]!
    b0den := ← natOf certified args[3]!
    sizeCap := ← natOf module (mkApp (mkConst ``Problem.sizeCap) problem)
    budget := entry.budget
    inputsRun := ← if covered then natOf listing count else pure 0
    sampleInput := inputText entry.sample
    sampleAnswer := ← ofExcept <| answerText reference entry.sample }
  if info.b0num.gcd info.b0den != 1 then throwError "{certified}: write the bound in lowest terms"
  return {
    entry, info, referenceName, reference
    forbids := (← operations.filterM fun (_, i) => forbidden problem i).map (·.1)
    oneAnswer := ← states (module ++ `oneAnswer) (mkApp (mkConst ``OneAnswer) problem)
    listing? := if covered then
        (env.getModuleIdxFor? listing).bind fun i => env.header.moduleNames[i.toNat]?.map (listing, ·)
      else none }

/-! ## What is written -/

def bound (f : Found) : String :=
  if f.info.b0den = 1 then toString f.info.b0num else s!"{f.info.b0num}/{f.info.b0den}"

def registry (all : List Found) : String :=
  let one (f : Found) :=
    let i := f.info
    s!"  \{ id := {i.id.quote}
    problemConst := {i.problemConst.quote}
    module := {i.module.quote}
    b0num := {i.b0num}
    b0den := {i.b0den}
    sizeCap := {i.sizeCap}
    budget := {i.budget}
    inputsRun := {i.inputsRun}
    sampleInput := {i.sampleInput.quote}
    sampleAnswer := {i.sampleAnswer.quote} }"
  s!"import BetterBound.ProblemInfo

/-! Written by `bb-registry` from the problems' own files. Do not change it by hand. -/

namespace BetterBound

/-- Every problem. -/
def problems : List ProblemInfo := [
{",\n".intercalate (all.map one)}]

/-- Look up a problem by its identifier. -/
def findProblem? (id : String) : Option ProblemInfo :=
  problems.find? (·.id = id)

end BetterBound
"

def listings (all : List Found) : String :=
  let some' := all.filterMap fun f => f.listing?.map (f.info.id, ·)
  s!"{"\n".intercalate (some'.map fun (_, _, module) => s!"import {module}")}

/-! Written by `bb-registry` from the problems' own files. Do not change it by hand. -/

namespace BetterBound

/-- The problems whose every input can be run, each with its inputs and answers. -/
def listings : List (String × Listing) := [
{",\n".intercalate (some'.map fun (id, listing, _) => s!"  ({id.quote}, {listing})")}]

end BetterBound
"

def json (f : Found) : Json := .mkObj [
  ("id", f.info.id), ("title", f.entry.title), ("summary", f.entry.summary),
  ("problemConst", f.info.problemConst), ("module", f.info.module),
  ("initialRecord", bound f), ("sizeCap", f.info.sizeCap), ("budget", f.info.budget),
  ("inputsRun", f.info.inputsRun), ("forbids", toJson f.forbids), ("oneAnswer", f.oneAnswer)]

/-- The submission that repeats the starting record: a program alone where that is enough,
and otherwise the reference program with its proof. -/
def submission (f : Found) : String × String :=
  if f.info.inputsRun > 0 then
    ("Submission.scm", "; The reference program, without a proof: the checker runs it on every input and
; writes the proof itself. It is accepted, but it earns nothing, because it does not
; beat the record it set.
" ++ f.reference.render ++ "\n")
  else
    let module := f.info.module.toName
    let reference := f.referenceName.replacePrefix module .anonymous
      |>.replacePrefix module.getPrefix .anonymous
    ("Submission.lean", s!"import {module}

/-! The reference program with its own bound: accepted, but it earns nothing,
because {bound f} does not beat the record of {bound f}. -/

open BetterBound BetterBound.Problems {module}

namespace BetterBoundSubmission

theorem certificate : Certified {module.replacePrefix module.getPrefix .anonymous}.problem {reference} {f.info.b0num} {f.info.b0den} :=
  reference_certified

end BetterBoundSubmission
")

def write (dir : System.FilePath) (all : List Found) : IO Unit := do
  let file (path text : String) := do
    let path := dir / path
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path text
  file "BetterBound/Registry.lean" (registry all)
  file "BetterBound/Listings.lean" (listings all)
  file "site/problems.json" ((Json.arr (all.map json).toArray).pretty ++ "\n")
  for f in all do
    file s!"site/programs/{f.info.id}.scm" <| f.reference.file
      [s!"Better Bound, {f.info.id}: the problem's reference program.",
       s!"The problem's starting record is {bound f} steps on average."]
      f.info.sampleInput f.info.sampleAnswer
    let (name, text) := submission f
    file s!"test-submissions/{f.info.id}/reference/{name}" text
    file s!"test-submissions/{f.info.id}/reference/expected.txt"
      s!"accepted {f.info.b0num}/{f.info.b0den}\n"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let list := `BetterBound.Problems
  let env ← importModules #[{ module := list }] {} (loadExts := true)
  let some i := env.getModuleIdx? list | throw (IO.userError s!"no module {list}")
  let modules := (env.header.moduleData[i.toNat]!.imports.map (·.module)).filter (list.isPrefixOf ·)
  let ((all, _), _) ← ((modules.toList.mapM (find ·)).run.toIO
    { fileName := "bb-registry", fileMap := default, maxHeartbeats := 0 } { env })
  let ids := all.map (·.info.id)
  if ids.eraseDups != ids then throw (IO.userError "two problems have the same id")
  write (args.headD ".") all
  IO.println s!"wrote the facts about {all.length} problems"
  return 0

end BetterBound.RegistryTool

unsafe def main (args : List String) : IO UInt32 := BetterBound.RegistryTool.main args
