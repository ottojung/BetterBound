import BetterBound.Problems
import BetterBound.Registry
import BetterBound.Listings

/-!
# The registry agrees with the problems

`scripts/problem-facts.lean` writes the facts that the checker and the recording tool use. Here the
kernel confirms them for every problem: that the reference program is proved at the
starting record (`$id-5198616055601012`), that the size cap is the definition's, and that
the inputs the checker runs are all of the problem's inputs.
-/

open Lean Meta BetterBound

/-- Have the kernel check that `proof` proves `type`. -/
def confirm (type proof : Expr) : MetaM Unit := do
  addDecl <| .thmDecl
    { name := ← mkFreshUserName `confirmed, levelParams := [], type, value := proof }

/-- `a = b` for numbers, by computing both. -/
def confirmSame (a b : Expr) : MetaM Unit := do
  confirm (← mkEq a b) (← mkEqRefl b)

run_meta
  let env ← getEnv
  let list := `BetterBound.Problems
  let some i := env.getModuleIdx? list | throwError "no module {list}"
  let modules := (env.header.moduleData[i.toNat]!.imports.map (·.module)).filter (list.isPrefixOf ·)
  unless problems.map (·.module.toName) == modules.toList do
    throwError "the registry does not have exactly the problems of {list}; run scripts/problem-facts.lean"
  unless (problems.filter (·.inputsRun > 0)).map (·.id) == listings.map (·.1) do
    throwError "the listings are not those of the problems whose inputs are run"
  for p in problems do
    let ns := p.module.toName
    let problem := mkConst (ns ++ `problem)
    unless p.problemConst.toName == ns ++ `problem do throwError "{p.id}: the constant's name"
    let certified := mkConst (ns ++ `reference_certified)
    let reference := (← inferType certified).getAppArgs[1]!
    confirm (mkApp4 (mkConst ``Certified) problem reference (mkNatLit p.b0num) (mkNatLit p.b0den))
      certified
    confirmSame (mkApp (mkConst ``Problem.sizeCap) problem) (mkNatLit p.sizeCap)
    if p.inputsRun > 0 then
      let listing := mkConst (ns ++ `listing)
      confirm (mkApp2 (mkConst ``Listing.Covers) listing problem) (mkConst (ns ++ `everyInput))
      confirmSame (mkApp (mkConst ``Listing.count) listing) (mkNatLit p.inputsRun)
