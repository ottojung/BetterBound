import Lean
import BetterBound.Registry
import Tools.Replay
import Tools.Export
import Tools.Decode
import Tools.Second

/-!
# `bb-check`: the trusted submission checker

Usage, run through `lake env` so that the trusted library is on the search path:

    lake env .lake/build/bin/bb-check PROBLEM-ID SUBMISSION.json

It never runs code from the submission and never loads a compiled file from it.
It reads the submission's declarations in the text form of `Tools.Export`, which
the Compile job writes with `bb-export`, loads only the trusted modules the submission
imports, sends every declaration
of the submission to Lean's kernel under the problem's proof-checking budget
(`$id-3591573085631838`), checks that the theorem `BetterBoundSubmission.certificate`
states exactly `BetterBound.Certified <problem> <program> num den`, and checks
that it uses no axioms beyond the three standard ones (`$id-0541852072237535`).
Last, it hands the certificate and everything it mentions to a second,
separately written kernel (`Tools.Second`, `$id-3569953765213771`); a submission is
accepted only if both kernels accept it.

It prints one JSON verdict on standard output and exits with 0 whether or not the
submission is accepted. A non-zero exit means the checker itself failed.
-/

open Lean

namespace BetterBound.Check

/-- The only axioms a certificate may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The name every submission must give its certificate. -/
def certificateName : Name := `BetterBoundSubmission.certificate

/-- A natural number literal, as Lean elaborates `7 : Nat`. -/
def natLit? (e : Expr) : Option Nat :=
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

/-- The parts of a certificate's statement. -/
structure Statement where
  problem : Name
  program : Expr
  num : Nat
  den : Nat

/-- Read `BetterBound.Certified P p num den` off the certificate's type, where `P`
must be a constant and `num`, `den` literals. -/
def readStatement (ty : Expr) : Except String Statement := do
  let args := ty.getAppArgs
  unless ty.getAppFn.isConstOf `BetterBound.Certified && args.size == 4 do
    throw "the certificate does not state `BetterBound.Certified P program num den`"
  let .const problem [] := args[0]! | throw "the problem must be named directly"
  let some num := natLit? args[2]! | throw "the bound's numerator must be a literal"
  let some den := natLit? args[3]! | throw "the bound's denominator must be a literal"
  if den == 0 then throw "the bound's denominator must not be 0"
  return { problem, program := args[1]!, num, den }

structure Verdict where
  accepted : Bool
  reason : String
  problem : String
  num : Nat := 0
  den : Nat := 1
  axioms : List String := []
  heartbeats : Nat := 0
  budget : Nat := 0
  /-- The certified program as a file for an ordinary R5RS Scheme. -/
  r5rs : Option String := none
  /-- The proof checkers that accepted the submission, in the order they ran. -/
  checkers : List String := []

def Verdict.toJson (v : Verdict) : Json :=
  Json.mkObj [
    ("accepted", v.accepted), ("reason", v.reason), ("problem", v.problem),
    ("num", v.num), ("den", v.den), ("axioms", Json.arr (v.axioms.toArray.map Json.str)),
    ("heartbeats", v.heartbeats), ("budget", v.budget),
    ("checkers", Json.arr (v.checkers.toArray.map Json.str))] |>.mergeObj
    (match v.r5rs with | some t => Json.mkObj [("r5rs", t)] | none => Json.mkObj [])

def check (problemId : String) (exportFile : System.FilePath) (budgetOverride : Option Nat := none) :
    IO Verdict := do
  let reject (reason : String) : Verdict :=
    { accepted := false, reason, problem := problemId }
  let some info := findProblem? problemId
    | return reject s!"unknown problem {problemId}"
  let info := { info with budget := budgetOverride.getD info.budget }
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
  let some cert := newConstants[certificateName]?
    | return reject s!"no theorem named {certificateName}"
  unless cert matches .thmInfo _ do
    return reject s!"{certificateName} must be a theorem"
  unless cert.levelParams.isEmpty do
    return reject "the certificate must not have universe parameters"
  let stmt ← match readStatement cert.type with
    | .ok s => pure s
    | .error e => return reject e
  if stmt.problem.toString != info.problemConst then
    return reject s!"the certificate is about {stmt.problem}, not {info.problemConst}"
  -- The statement must mean what the trusted library says: `Certified` and the
  -- problem must come from the trusted modules, not from the submission.
  for n in [`BetterBound.Certified, stmt.problem] do
    if newConstants.contains n || (base.find? n).isNone then
      return reject s!"{n} must come from the trusted library; import {info.module}"
  let start ← IO.getNumHeartbeats
  let budget := info.budget * 1000
  let kenv ← try Replay.replay newConstants base (start + budget)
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
  let axs ← match axiomsOf kenv certificateName with
    | .ok a => pure a
    | .error e => return reject e
  let bad := axs.filter (!allowedAxioms.contains ·)
  let axStrs := axs.map toString
  unless bad.isEmpty do
    return { reject s!"the certificate uses forbidden axioms: {bad}" with
      axioms := axStrs, heartbeats := used, budget := info.budget }
  let bound := if stmt.den == 1 then toString stmt.num else s!"{stmt.num}/{stmt.den}"
  let p ← match Decode.decodeProgram kenv stmt.program with
    | .ok p => pure p
    | .error e => return reject s!"the certified program could not be read back as R5RS: {e}"
  let r5rs := p.file [s!"Better Bound, {problemId}: a program accepted by the checker,",
    s!"proved to take at most {bound} steps on average."] info.sampleInput info.sampleAnswer
  if let .error e ← Second.check kenv certificateName then
    return { accepted := false, reason := e, problem := problemId,
             checkers := [Second.leanName], num := stmt.num, den := stmt.den,
             axioms := axStrs, heartbeats := used, budget := info.budget }
  return { accepted := true, reason := "accepted", problem := problemId,
           checkers := [Second.leanName, Second.checkerName],
           num := stmt.num, den := stmt.den, axioms := axStrs,
           heartbeats := used, budget := info.budget, r5rs := some r5rs }

end BetterBound.Check

def main (args : List String) : IO UInt32 := do
  match args with
  | [problemId, file] =>
    IO.println (← BetterBound.Check.check problemId file).toJson.compress
    return 0
  | [problemId, file, budget] =>
    let some b := budget.toNat? | IO.eprintln "the budget must be a number"; return 2
    IO.println (← BetterBound.Check.check problemId file (some b)).toJson.compress
    return 0
  | _ =>
    IO.eprintln "usage: bb-check PROBLEM-ID SUBMISSION.json [BUDGET]"
    return 2
