import BetterBound.Certify
import BetterBound.Entry
import BetterBound.Reader
import Tools.Runner

/-!
# What the tools and the site know about a problem

    lake env lean --run scripts/problem-facts.lean NAME ...

A problem's own files say everything about it once (`BetterBound.Entry`). For each problem
`BetterBound/Problems/NAME.lean` this reads the facts off its definition and prints them as one
line of JSON. `scripts/problem-facts.py` calls it and writes them to `site/problems.json`.
-/

open Lean Meta

namespace BetterBound.ProblemFacts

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

/-- The facts about one problem, in the order in which they are written. -/
unsafe def facts (module : Name) : MetaM (List (String × Json)) := do
  let problem := mkConst (module ++ `problem)
  let entry ← ofExcept <| (← getEnv).evalConstCheck Entry (← getOptions) ``Entry (module ++ `entry)
  let listing := module ++ `listing
  let inputs ← if (← getEnv).contains listing then do
      let covers := module ++ `everyInput
      let claim ← mkAppM ``Listing.Covers #[mkConst listing, problem]
      unless (← getEnv).contains covers && (← isDefEq (← inferType (mkConst covers)) claim) do
        throwError "{module} has a listing, so its EveryInput.lean has to prove {covers} : {claim}"
      natOf listing (mkApp (mkConst ``Listing.count) (mkConst listing))
    else pure 0
  return [
    ("id", entry.id), ("title", entry.title), ("summary", entry.summary),
    ("problemConst", toString (module ++ `problem)), ("module", toString module),
    ("maxSize", ← natOf module (mkApp (mkConst ``Problem.maxSize) problem)), ("budget", entry.budget),
    ("inputsRun", inputs), ("forbids", toJson ((← forbidden problem).map Op.name)),
    ("severalAnswers", entry.severalAnswers),
    ("sample", " ".intercalate (entry.sample.map Data.text))]

unsafe def main (names : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modules := names.map (`BetterBound.Problems ++ ·.toName)
  let lemmas ← (modules.map (· ++ `EveryInput)).filterM fun m =>
    (modToFilePath "." m "lean").pathExists
  let env ← importModules
    ((`BetterBound.Certify :: modules ++ lemmas).map fun module => { module }).toArray {} (loadExts := true)
  for module in modules do
    let (found, _, _) ← MetaM.toIO (facts module)
      { fileName := "problem-facts", fileMap := default, maxHeartbeats := 0 } { env }
    IO.println <| "{" ++ ",\n  ".intercalate (found.map fun (k, v) => s!"{k.quote}: {v.compress}") ++ "}\n"
  return 0

end BetterBound.ProblemFacts

unsafe def main (args : List String) : IO UInt32 := BetterBound.ProblemFacts.main args
