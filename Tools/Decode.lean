import Lean
import BetterBound.Scheme

/-!
# Reading a checked program back from the kernel

After `bb-check` accepts a certificate `Certified P p num den`, the program `p`
is a term in the kernel's environment. `decodeProgram` reduces it with the
kernel, one constructor at a time, and reads it as a `Scheme.Program`, so that
the checker can print the very program it certified as R5RS text. It runs
nothing from the submission: the kernel only unfolds definitions that it has
already checked. A term that does not reduce to constructors and literals gives
an error, and the checker then rejects the submission.
-/

open Lean

namespace BetterBound.Decode

abbrev M := ReaderT Environment (Except String)

/-- The term reduced until a constructor, a literal or something else is on top. -/
def whnf (e : Lean.Expr) : M Lean.Expr := do
  match Kernel.whnf (← read) {} e with
  | .ok e => return e
  | .error _ => throw "the kernel could not reduce the program"

/-- The constructor on top of `e` and its fields, without its parameters. -/
def ctor (e : Lean.Expr) : M (Name × Array Lean.Expr) := do
  let e ← whnf e
  let .const n _ := e.getAppFn | throw "the program does not reduce to constructors"
  let some (.ctorInfo c) := (← read).find? n | throw s!"{n} is not a constructor"
  return (n, e.getAppArgs.extract c.numParams e.getAppNumArgs)

partial def nat (e : Lean.Expr) : M Nat := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return n
  match e.getAppFn, e.getAppArgs with
  | .const ``Nat.zero _, #[] => return 0
  | .const ``Nat.succ _, #[x] => return (← nat x) + 1
  | _, _ => throw "a number in the program does not reduce to a literal"

def string (e : Lean.Expr) : M String := do
  let e ← whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ => throw "a name in the program does not reduce to a literal"

partial def list {α : Type} (f : Lean.Expr → M α) (e : Lean.Expr) : M (List α) := do
  match ← ctor e with
  | (``List.nil, _) => return []
  | (``List.cons, #[a, b]) => return (← f a) :: (← list f b)
  | (n, _) => throw s!"expected a list, found {n}"

def pair {α β : Type} (f : Lean.Expr → M α) (g : Lean.Expr → M β) (e : Lean.Expr) : M (α × β) := do
  match ← ctor e with
  | (``Prod.mk, #[a, b]) => return (← f a, ← g b)
  | (n, _) => throw s!"expected a pair, found {n}"

def expr (e : Lean.Expr) : M Scheme.Expr := do
  match ← ctor e with
  | (``Scheme.Expr.lit, #[n]) => return .lit (← nat n)
  | (``Scheme.Expr.var, #[x]) => return .var (← nat x)
  | (``Scheme.Expr.add, #[x, k]) => return .add (← nat x) (← nat k)
  | (``Scheme.Expr.sub, #[x, k]) => return .sub (← nat x) (← nat k)
  | (``Scheme.Expr.makeVector, #[x]) => return .makeVector (← nat x)
  | (``Scheme.Expr.vectorRef, #[v, i]) => return .vectorRef (← nat v) (← nat i)
  | (``Scheme.Expr.vectorLength, #[v]) => return .vectorLength (← nat v)
  | (``Scheme.Expr.toNumber, #[v]) => return .toNumber (← nat v)
  | (``Scheme.Expr.toVector, #[n]) => return .toVector (← nat n)
  | (n, _) => throw s!"expected a value, found {n}"

def test (e : Lean.Expr) : M Scheme.Test := do
  match ← ctor e with
  | (``Scheme.Test.eq, #[a, b]) => return .eq (← nat a) (← nat b)
  | (``Scheme.Test.ne, #[a, b]) => return .ne (← nat a) (← nat b)
  | (n, _) => throw s!"expected a test, found {n}"

partial def form (e : Lean.Expr) : M Scheme.Form := do
  match ← ctor e with
  | (``Scheme.Form.set, #[x, v]) => return .set (← nat x) (← expr v)
  | (``Scheme.Form.vectorSet, #[v, i, b]) => return .vectorSet (← nat v) (← nat i) (← nat b)
  | (``Scheme.Form.seq, #[a, b]) => return .seq (← form a) (← form b)
  | (``Scheme.Form.ite, #[c, t, f]) => return .ite (← test c) (← form t) (← form f)
  | (``Scheme.Form.ifThen, #[c, t]) => return .ifThen (← test c) (← form t)
  | (``Scheme.Form.call, #[f, args]) => return .call (← nat f) (← list expr args)
  | (n, _) => throw s!"expected a form, found {n}"

def fn (e : Lean.Expr) : M Scheme.Fn := do
  match ← ctor e with
  | (``Scheme.Fn.mk, #[name, ps, body]) =>
    return { name := ← string name, params := ← list nat ps, body := ← form body }
  | (n, _) => throw s!"expected a procedure, found {n}"

def program (e : Lean.Expr) : M Scheme.Program := do
  match ← ctor e with
  | (``Scheme.Program.mk, #[name, vars, defs, fns, body, result]) =>
    return { name := ← string name, vars := ← list string vars,
             defs := ← list (pair nat expr) defs, fns := ← list fn fns,
             body := ← list form body, result := ← nat result }
  | (n, _) => throw s!"expected a program, found {n}"

/-- Read the program `e` from the kernel's environment `env`. -/
def decodeProgram (env : Kernel.Environment) (e : Lean.Expr) : Except String Scheme.Program :=
  (program e).run (Environment.ofKernelEnv env)

end BetterBound.Decode
