import BetterBound.ProblemInfo
import BetterBound.Problems
import Tools.Runner
import Tools.Verdict

/-!
# Everything the tools and the site know about the problems

    lake build BetterBound.ProblemInfo BetterBound.Problems Tools
    lake env lean --run scripts/problem-facts.lean [DIR]

A problem's own files say everything about it once (`BetterBound.Entry`). This tool goes
through the problems that `BetterBound/Problems.lean` imports, in that order, reads the facts
off their definitions and theorems, and writes, under DIR or here:

* `BetterBound/Registry.lean`, for the checker;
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

namespace BetterBound.ProblemFacts

/-- One problem, with what was read off its definition. -/
structure Found where
  entry : Entry
  info : ProblemInfo
  reference : Program
  /-- The operations that a program may not use. -/
  forbids : List Op
  /-- The program that says whether an answer is right, if there can be several. -/
  judge? : Option Program
  /-- The problem's list of all inputs, and the module it is in. -/
  listing? : Option (Name × Name)

/-- The number that an expression comes to; `whose` names what it belongs to. -/
def natOf (whose : Name) (e : Lean.Expr) : MetaM Nat := do
  match ← whnf e with
  | .lit (.natVal n) => return n
  | e' => throwError "{whose}: {e} does not come to a number, only to {e'}"

/-- The list `os`, if the problem's `Behaves` is `Program.Without os`, or nothing if it asks
for nothing. -/
unsafe def forbidden (problem : Lean.Expr) : MetaM (List Op) := do
  let behaves := mkApp (mkConst ``Problem.Behaves) problem
  if ← isDefEq behaves (.lam `p (mkConst ``Program) (mkConst ``True) .default) then return []
  let type := mkApp (mkConst ``List [0]) (mkConst ``Op)
  let os ← mkFreshExprMVar type
  unless ← isDefEq behaves (mkApp (mkConst ``Program.Without) os) do
    throwError "{problem} asks something of a program that this tool cannot read; \
      it knows only `Program.Without <operations>`"
  evalExpr (List Op) type (← instantiateMVars os)

unsafe def find (module : Name) : MetaM Found := do
  let env ← getEnv
  let opts ← getOptions
  let problem := mkConst (module ++ `problem)
  let entry ← ofExcept <| env.evalConstCheck Entry opts ``Entry (module ++ `entry)
  let theorem? (name : Name) : MetaM (Option Lean.Expr) := do
    match env.find? (module ++ name) with
    | some (.thmInfo t) => return some t.type
    | _ => return none
  let program (name : Name) : MetaM Program := do
    let p ← ofExcept <| env.evalConstCheck Program opts ``Program name
    unless (Reader.read p.text).toOption.map toExpr == some (toExpr p) do
      throwError "the text of {name} does not read as the same program"
    return p
  let some certified ← theorem? `reference_certified
    | throwError "there is no theorem {module ++ `reference_certified}"
  let args := certified.getAppArgs
  unless certified.isAppOfArity ``Certified 4 && args[0]! == problem && args[1]!.isConst do
    throwError "{module}: reference_certified must state `Certified problem PROGRAM NUM DEN`"
  let reference ← program args[1]!.constName!
  let judge? ← match ← theorem? `oneAnswer, ← theorem? `judge_right with
    | some t, _ =>
      unless t == mkApp (mkConst ``Problem.OneAnswer) problem do
        throwError "{module}: oneAnswer must state `problem.OneAnswer`"
      pure none
    | none, some t =>
      let judge := module ++ `judge
      unless t == mkApp2 (mkConst ``Problem.Judges) problem (mkConst judge) do
        throwError "{module}: judge_right must state `problem.Judges judge`"
      some <$> program judge
    | none, none => throwError "{module} needs a theorem oneAnswer, or a program judge and a \
        theorem judge_right"
  let listing := module ++ `listing
  let covered := (← theorem? `everyInput).isSome
  let answer ← match Runner.run 100000000 reference entry.sample with
    | .ok (v, s) => match s.data v with
      | some d => pure d
      | none => throwError "{module}: the answer to the sample is too large"
    | .error _ => throwError "{module}: the reference program has no answer to the sample"
  let num ← natOf module args[2]!
  let den ← natOf module args[3]!
  if num.gcd den != 1 then throwError "{module}: write the bound in lowest terms"
  return {
    entry, reference, judge?, forbids := ← forbidden problem
    info := {
      id := entry.id
      module := toString module
      num, den
      maxSize := (← natOf module (mkApp (mkConst ``Problem.maxSize) problem))
      budget := entry.budget
      inputsRun := (← if covered then natOf listing (mkApp (mkConst ``Listing.count) (mkConst listing))
        else pure 0)
      sample := entry.sample
      sampleAnswer := answer }
    listing? := if covered then
        (env.getModuleIdxFor? listing).bind fun i => env.header.moduleNames[i.toNat]?.map (listing, ·)
      else none }

/-! ## What is written -/

def bound (f : Found) : String := ratText (mkRat f.info.num f.info.den)

partial def term : Data → String
  | .int n => if n < 0 then s!".int ({n})" else s!".int {n}"
  | .bool b => s!".bool {b}"
  | .vec ds => s!".vec {terms ds}"
where terms (ds : List Data) : String := s!"[{", ".intercalate (ds.map term)}]"

def note := "/-! Written by `scripts/problem-facts.lean` from the problems' own files. Do not change it by hand. -/"

def registry (all : List Found) : String :=
  let one (f : Found) :=
    let i := f.info
    s!"  \{ id := {i.id.quote}
    module := {i.module.quote}
    num := {i.num}
    den := {i.den}
    maxSize := {i.maxSize}
    budget := {i.budget}
    inputsRun := {i.inputsRun}
    sample := {term.terms i.sample}
    sampleAnswer := {term i.sampleAnswer} }"
  s!"import BetterBound.ProblemInfo

{note}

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
  let few := all.filterMap fun f => f.listing?.map (f.info.id, ·)
  s!"{"\n".intercalate (few.map fun (_, _, module) => s!"import {module}")}

{note}

namespace BetterBound

/-- The problems whose every input can be run, each with its inputs and answers. -/
def listings : List (String × Listing) := [
{",\n".intercalate (few.map fun (id, listing, _) => s!"  ({id.quote}, {listing})")}]

end BetterBound
"

def json (f : Found) : String :=
  let fields : List (String × Json) := [
    ("id", f.info.id), ("title", f.entry.title), ("summary", f.entry.summary),
    ("problemConst", f.info.module ++ ".problem"), ("module", f.info.module),
    ("initialRecord", bound f), ("maxSize", f.info.maxSize), ("budget", f.info.budget),
    ("inputsRun", f.info.inputsRun), ("forbids", toJson (f.forbids.map Op.name)),
    ("judge", (f.judge?.map Program.text).getD ""),
    ("sample", " ".intercalate (f.info.sample.map Data.text)),
    ("sampleAnswer", f.info.sampleAnswer.written)]
  " {" ++ ",\n  ".intercalate (fields.map fun (k, v) => s!"{k.quote}: {v.compress}") ++ "}"

def write (dir : System.FilePath) (all : List Found) : IO Unit := do
  let file (path text : String) := do
    let path := dir / path
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path text
  file "BetterBound/Registry.lean" (registry all)
  file "BetterBound/Listings.lean" (listings all)
  file "site/problems.json" ("[\n" ++ ",\n".intercalate (all.map json) ++ "\n]\n")
  for f in all do
    file s!"site/programs/{f.info.id}.scm" <| f.reference.file
      [s!"Better Bound, {f.info.id}: the problem's reference program.",
       s!"The problem's starting record is {bound f} steps on average."]
      f.info.sample f.info.sampleAnswer
    let folder := s!"test-submissions/{f.info.id}/reference"
    file s!"{folder}/program.scm" f.reference.text
    file s!"{folder}/proof.lean" <| f.info.proofFile f.info.num f.info.den <|
      if f.info.inputsRun > 0 then runEveryInput else "reference_certified"
    file s!"{folder}/expected.txt" s!"accepted {bound f}\n"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let list := `BetterBound.Problems
  let env ← importModules #[{ module := list }] {} (loadExts := true)
  let some i := env.getModuleIdx? list | throw (IO.userError s!"no module {list}")
  let modules := (env.header.moduleData[i.toNat]!.imports.map (·.module)).filter (list.isPrefixOf ·)
  let (all, _, _) ← MetaM.toIO (modules.toList.mapM fun m => find m)
    { fileName := "problem-facts", fileMap := default, maxHeartbeats := 0 } { env }
  let ids := all.map (·.info.id)
  if ids.eraseDups != ids then throw (IO.userError "two problems have the same id")
  write (args.headD ".") all
  IO.println s!"wrote the facts about {all.length} problems"
  return 0

end BetterBound.ProblemFacts

unsafe def main (args : List String) : IO UInt32 := BetterBound.ProblemFacts.main args
