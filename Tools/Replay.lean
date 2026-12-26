import Lean

/-!
# Replaying a submission through the kernel, under a budget

This is Lean's own `Lean.Kernel.Environment.replay` (Copyright (c) 2023 Kim
Morrison, Apache 2.0), changed in one way: every declaration is sent to the
kernel with a heartbeat limit, so a submission whose proofs need more checking
than its problem's budget is stopped. The total heartbeats used are measured by
the caller.
-/

open Lean

namespace BetterBound.Replay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo
  /-- The heartbeat count at which the budget runs out. -/
  limit : Nat
  /-- The whole budget, in heartbeats. -/
  budget : Nat

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def throwKernelException (ex : Kernel.Exception) : M Unit := do
  if ex matches .deterministicTimeout then throw <| .userError "proof-checking budget exhausted"
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Send one declaration to the kernel. The kernel compares its limit with a count of its
own that runs on over all declarations and is never ahead of `IO.getNumHeartbeats`, so it
gets the whole budget each time. What was used in all is checked before each declaration
and after the last. -/
def addDecl (d : Declaration) : M Unit := do
  if (← IO.getNumHeartbeats) ≥ (← read).limit then
    throw <| .userError "proof-checking budget exhausted"
  match (← get).env.addDeclCore (← read).budget.toUSize 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo   info => addDecl (Declaration.defnDecl   info)
        | .thmInfo    info =>
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name && info.type == info'.type &&
                info.levelParams == info'.levelParams && info.all == info'.all then
              return
          addDecl (Declaration.thmDecl    info)
        | .axiomInfo  info => addDecl (Declaration.axiomDecl  info)
        | .opaqueInfo info => addDecl (Declaration.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun ci => do
            pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
              pure ((← read).newConstants[n]!))
          for (ci, ctors) in ctorInfo do
            replayConstants ci.getUsedConstantsAsSet
            for ctor in ctors do
              replayConstants ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
            { name := ci.name
              type := ci.type
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
          addDecl (Declaration.inductDecl lparams nparams types false)
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          throw <| .userError "a submission may not declare the quotient type"
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| .userError s!"while replaying declaration '{name}':\n{ex}"

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

/-- Send every constant in `newConstants` to the kernel, on top of `env`, stopping
once `budget` heartbeats are used. Unsafe and partial constants are not
added, so nothing checked can depend on them. -/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment)
    (budget : Nat) : IO Kernel.Environment := do
  let limit := (← IO.getNumHeartbeats) + budget
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants, limit, budget }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end BetterBound.Replay
