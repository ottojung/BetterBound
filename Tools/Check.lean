import Lean
import BetterBound.Registry
import Tools.Export
import Tools.Replay
import Tools.Runner
import Tools.Second
import Tools.Verdict

/-!
# `bb-check`: the trusted submission checker

Usage, run through `lake env` so that the trusted library is on the search path:

    lake env .lake/build/bin/bb-check PROBLEM program.scm SUBMISSION.json

A submission is a program, `program.scm`, and a proof about it, `proof.lean`. SUBMISSION.json
is the text form of the compiled proof (`Tools.Export`), which the Compile job writes with
`bb-export`.

The checker never runs code from the submission and never loads a compiled file from it.
It reads `program.scm` itself. It reads the proof's declarations from their text form, loads
only the trusted modules they import, and sends every declaration to Lean's kernel under the
problem's proof-checking budget (`$id-3591573085631838`).

The statement that counts is not the one the submission wrote. The checker writes
`Certified <problem> <program> num den` itself, from the registered problem, the program it
read and plain numerals. Of the submission's theorem `Submission.certificate` it reads only
which bound it claims. Then it has the kernel confirm that the theorem proves the checker's
own statement, and checks that it uses no axioms beyond the three standard ones
(`$id-0541852072237535`).

Last, it hands the statement and everything it mentions to a second, separately written
kernel (`Tools.Second`, `$id-3569953765213771`). A submission is accepted only if both kernels
accept it.

It prints one JSON verdict on standard output and exits with 0 whether or not the
submission is accepted. A non-zero exit means the checker itself failed.
-/

open Lean

namespace BetterBound.Check

/-- The only axioms a certificate may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The name every submission must give its certificate. -/
def certificateName : Name := `Submission.certificate

/-- The name of the theorem that states what the verdict says, in the checker's own
words. -/
def checkedName : Name := `BetterBoundChecked.statement

/-- A natural number literal, as Lean elaborates `7 : Nat`. This only reads what the
certificate seems to say. That it does say so is for the kernel to confirm
(`checkedName`). -/
def natLit? (e : Lean.Expr) : Option Nat :=
  e.rawNatLit? <|> e.nat?

/-- Every axiom a constant depends on, following definitions, theorems and types. -/
partial def axiomsOf (env : Kernel.Environment) (root : Name) : Except String (List Name) := do
  let mut seen : NameSet := {}
  let mut todo : List Name := [root]
  let mut axs : List Name := []
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => throw s!"unknown constant {n}"
      | some ci =>
        if ci matches .axiomInfo _ then axs := n :: axs
        todo := ci.getUsedConstantsAsSet.toList ++ todo
  return axs.reverse

/-- The most digits that a bound's numerator and denominator may have. Any fraction is a
bound, but every ledger and page that shows it has to carry it along. -/
def maxDigits : Nat := 1000

/-- The module that a constant of the trusted library was loaded from. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

/-- The parts of a certificate's statement. -/
structure Statement where
  problem : Name
  program : Lean.Expr
  num : Nat
  den : Nat

/-- Read `BetterBound.Certified P p num den` off the certificate's type, where `P`
must be a constant and `num`, `den` literals. -/
def readStatement (ty : Lean.Expr) : Except String Statement := do
  let args := ty.getAppArgs
  unless ty.getAppFn.isConstOf `BetterBound.Certified && args.size == 4 do
    throw "the certificate does not state `Certified <problem> <program> NUM DEN`"
  let .const problem [] := args[0]! | throw "the problem must be named directly"
  let some num := natLit? args[2]! | throw "the bound's numerator must be written as a number"
  let some den := natLit? args[3]! | throw "the bound's denominator must be written as a number"
  if num = 0 || den = 0 then throw "the bound's numerator and denominator must be at least 1"
  if max num den ≥ 10 ^ maxDigits then
    throw s!"the bound's numerator and denominator can have at most {maxDigits} digits each"
  return { problem, program := args[1]!, num, den }

def check (problemId : String) (programFile exportFile : System.FilePath)
    (budgetOverride : Option Nat := none) : IO Verdict := do
  let reject (reason : String) : Verdict :=
    { accepted := false, reason, problem := problemId }
  let some info := findProblem? problemId
    | return reject s!"unknown problem {problemId}"
  let info := { info with budget := budgetOverride.getD info.budget }
  let source ← IO.FS.readBinFile programFile
  let program ← match Runner.readProgram source info.maxSize with
    | .ok p => pure p
    | .error e => return reject e
  let sub ← match ← Export.readFile exportFile with
    | .ok s => pure s
    | .error e => return reject s!"the submission's text form was rejected: {e}"
  initSearchPath (← findSysroot)
  -- Only modules that exist in the trusted build can be imported; a missing one
  -- stops the check here.
  let env ← try importModules (sub.imports.map ({ module := · })) {} (loadExts := false)
    catch e => return reject s!"the submission imports something outside the trusted build: {e}"
  let base := env.toKernelEnv
  let newConstants := sub.constants
  if newConstants.contains checkedName then
    return reject s!"{checkedName} is a name that only the checker uses"
  let some cert := newConstants[certificateName]?
    | return reject s!"no theorem named {certificateName}"
  unless cert matches .thmInfo _ do
    return reject s!"{certificateName} must be a theorem"
  unless cert.levelParams.isEmpty do
    return reject "the certificate must not have universe parameters"
  let stmt ← match readStatement cert.type with
    | .ok s => pure s
    | .error e => return reject e
  let problemName := info.module.toName ++ `problem
  if stmt.problem != problemName then
    return reject s!"the certificate is about {stmt.problem}, not {problemName}"
  -- The statement must mean what the trusted library says: `Certified` and the
  -- problem must come from the trusted modules, not from the submission.
  for n in [`BetterBound.Certified, problemName] do
    if newConstants.contains n || (base.find? n).isNone then
      return reject s!"{n} must come from the trusted library; import {info.module}"
  unless moduleOf env `BetterBound.Certified == some `BetterBound.Problem &&
      moduleOf env problemName == some info.module.toName do
    return reject s!"the statement does not come from the modules that define it"
  let start ← IO.getNumHeartbeats
  let budget := info.budget * 1000
  let kenv ← try Replay.replay newConstants base budget
    catch e => return { reject s!"the kernel rejected the submission: {e}" with budget := info.budget }
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used > info.budget then
    return { reject "the proofs need more checking than the problem's budget allows" with
      heartbeats := used, budget := info.budget }
  -- The checked certificate must be exactly the stored one.
  match kenv.find? certificateName with
  | some (.thmInfo t) =>
    unless t.type == cert.type do return reject "certificate changed during replay"
  | _ => return reject "the certificate was not added by the kernel"
  let theorem? (type value : Lean.Expr) := kenv.addDeclCore budget.toUSize 0
    (.thmDecl { name := checkedName, levelParams := [], all := [checkedName], type, value })
    (cancelTk? := none)
  -- What the verdict says, written by the checker and confirmed by the kernel.
  let statement := mkApp4 (mkConst `BetterBound.Certified) (mkConst problemName) (toExpr program)
    (mkRawNatLit stmt.num) (mkRawNatLit stmt.den)
  let kenv ← match theorem? statement (mkConst certificateName) with
    | .ok e => pure e
    | .error _ =>
      let type := mkConst ``Program
      let same := theorem? (mkApp3 (mkConst ``Eq [1]) type stmt.program (toExpr program))
        (mkApp2 (mkConst ``Eq.refl [1]) type (toExpr program))
      return reject <| if same matches .ok _ then
          s!"the certificate does not prove the bound {stmt.num}/{stmt.den} that it seems to state"
        else "the certificate is about another program than the one in program.scm"
  let axs ← match axiomsOf kenv checkedName with
    | .ok a => pure a
    | .error e => return reject e
  let bad := axs.filter (!allowedAxioms.contains ·)
  let axStrs := axs.map toString
  unless bad.isEmpty do
    return { reject s!"the certificate uses forbidden axioms: {bad}" with
      axioms := axStrs, heartbeats := used, budget := info.budget }
  let verdict := { reject "" with axioms := axStrs, heartbeats := used, budget := info.budget }
  if let .error e ← Second.check kenv checkedName then
    return { verdict with reason := e, checkers := [Second.leanName] }
  let bound := ratText (mkRat stmt.num stmt.den)
  -- The example in the program's file is what this program answers, if it does so soon. An
  -- input can have several right answers.
  let answer := match Runner.run 100000000 program info.sample with
    | .ok (v, s) => (s.data v).getD info.sampleAnswer
    | .error _ => info.sampleAnswer
  return { verdict with
    accepted := true, reason := "accepted", bound
    checkers := [Second.leanName, Second.checkerName]
    r5rs := program.file [s!"Better Bound, {problemId}: a program accepted by the checker,",
      s!"proved to take at most {bound} steps on average."] info.sample answer
      (String.fromUTF8! source) }

end BetterBound.Check

def main (args : List String) : IO UInt32 := do
  let run (problemId program file : String) (budget : Option Nat) : IO UInt32 := do
    IO.println (← BetterBound.Check.check problemId program file budget).toJson.compress
    return 0
  match args with
  | [problemId, program, file] => run problemId program file none
  | [problemId, program, file, budget] => match budget.toNat? with
    | some b => run problemId program file (some b)
    | none => IO.eprintln "the budget must be a number"; return 2
  | _ => IO.eprintln "usage: bb-check PROBLEM program.scm SUBMISSION.json [BUDGET]"; return 2
