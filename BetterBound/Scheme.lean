import Lean
import BetterBound.Lang

/-!
# Scheme syntax for the language

Programs are written in Scheme syntax with named variables. A file declares its
variables once, and each name stands for one register: the first name for
register 0, the next for register 1, and so on.

```
scheme_variables bits n answer
```

A statement written as `[scheme| ... ]` and a program written as
`[scheme| (define (f x) ... result) ]` then use those names. A piece written as
`def piece : Stmt := [scheme| ... ]` is used inside another as `(piece)`: its
statements are put in its place, so it costs exactly what they cost.
-/

namespace BetterBound.Lang

/-- Declare the variables of a program, numbered from 0. -/
scoped syntax (name := schemeVariables) "scheme_variables" ident+ : command

macro_rules
  | `(scheme_variables $xs*) => do
    let mut cmds := #[]
    for h : i in [0:xs.size] do
      let x := xs[i]
      let n := Lean.mkIdent (`Var ++ x.getId)
      cmds := cmds.push (← `(/-- A variable of the program. -/ abbrev $n : Nat := $(Lean.quote i)))
    return Lean.mkNullNode cmds

/-- The register a declared variable stands for. -/
scoped syntax (name := schemeVar) "scheme_var%" ident : term

open Lean Elab Term Meta in
elab_rules : term
  | `(scheme_var% $x) => do
    let e ← try
        withoutErrToSorry <| elabTerm (mkIdent (`Var ++ x.getId)) (some (mkConst ``Nat))
      catch _ =>
        throwErrorAt x "unknown variable '{x.getId}': declare it with scheme_variables"
    let some n ← (evalNat (← whnf (← instantiateMVars e))).run
      | throwErrorAt x "'{x.getId}' is not a declared variable"
    return mkNatLit n

/-- Statements in Scheme syntax. -/
declare_syntax_cat scheme_stmt
/-- Conditions in Scheme syntax. -/
declare_syntax_cat scheme_cond
/-- What `set!` can store in a variable. -/
declare_syntax_cat scheme_val
/-- A whole program in Scheme syntax. -/
declare_syntax_cat scheme_prog

scoped syntax "(" "=" ident ident ")" : scheme_cond
scoped syntax "(" &"not" "(" "=" ident ident ")" ")" : scheme_cond

scoped syntax num : scheme_val
scoped syntax ident : scheme_val
scoped syntax "(" "+" ident num ")" : scheme_val
scoped syntax "(" "-" ident num ")" : scheme_val
scoped syntax "(" "make-vector" ident ")" : scheme_val
scoped syntax "(" "vector-ref" ident ident ")" : scheme_val
scoped syntax "(" "vector-length" ident ")" : scheme_val
scoped syntax "(" "vector->number" ident ")" : scheme_val
scoped syntax "(" "number->vector" ident ")" : scheme_val

scoped syntax "(" &"set!" ident scheme_val ")" : scheme_stmt
scoped syntax "(" "vector-set!" ident ident ident ")" : scheme_stmt
scoped syntax "(" &"begin" scheme_stmt* ")" : scheme_stmt
scoped syntax "(" "if" scheme_cond scheme_stmt scheme_stmt ")" : scheme_stmt
scoped syntax "(" &"when" scheme_cond scheme_stmt+ ")" : scheme_stmt
scoped syntax "(" "while" scheme_cond scheme_stmt+ ")" : scheme_stmt
/-- Use a piece defined elsewhere as `def piece : Stmt := [scheme| ... ]`. -/
scoped syntax "(" ident ")" : scheme_stmt

scoped syntax "(" &"define" "(" ident ident ")" scheme_stmt* ident ")" : scheme_prog

/-- A whole program in Scheme syntax. -/
scoped syntax "[scheme|" scheme_prog "]" : term
/-- A statement in Scheme syntax. -/
scoped syntax "[scheme|" scheme_stmt "]" : term
/-- A statement in Scheme syntax. -/
scoped syntax "[scheme_stmt|" scheme_stmt "]" : term
/-- A condition in Scheme syntax. -/
scoped syntax "[scheme_cond|" scheme_cond "]" : term
/-- Several statements one after another. -/
scoped syntax "[scheme_block|" scheme_stmt* "]" : term

macro_rules
  | `([scheme_cond| (= $a $b)]) => `(Cond.eq (scheme_var% $a) (scheme_var% $b))
  | `([scheme_cond| (not (= $a $b))]) => `(Cond.ne (scheme_var% $a) (scheme_var% $b))

/-- `x := x + k` or `x := x - k`, as `k` steps of `inc` or `dec`. -/
private def addSteps (x : Lean.Ident) (k : Lean.NumLit) (up : Bool) :
    Lean.MacroM (Lean.TSyntax `term) := do
  let o ← if up then `(Op.inc (scheme_var% $x)) else `(Op.dec (scheme_var% $x))
  if k.getNat == 1 then `(Stmt.op $o) else `(Stmt.rep $k (Stmt.op $o))

macro_rules
  | `([scheme_block| $s:scheme_stmt]) => `([scheme_stmt| $s])
  | `([scheme_block| $ss*]) => do
    let ts ← ss.mapM fun s => `([scheme_stmt| $s])
    `(Stmt.block [$ts,*])

macro_rules
  | `([scheme_stmt| (set! $x $n:num)]) => `(Stmt.op (Op.const (scheme_var% $x) $n))
  | `([scheme_stmt| (set! $x $y:ident)]) => `(Stmt.op (Op.copy (scheme_var% $x) (scheme_var% $y)))
  | `([scheme_stmt| (set! $x (+ $y $k))]) => do
    let add ← addSteps x k true
    if x.getId == y.getId then return add
    `(Stmt.seq (Stmt.op (Op.copy (scheme_var% $x) (scheme_var% $y))) $add)
  | `([scheme_stmt| (set! $x (- $y $k))]) => do
    let sub ← addSteps x k false
    if x.getId == y.getId then return sub
    `(Stmt.seq (Stmt.op (Op.copy (scheme_var% $x) (scheme_var% $y))) $sub)
  | `([scheme_stmt| (set! $x (make-vector $n))]) =>
    `(Stmt.op (Op.mkvec (scheme_var% $x) (scheme_var% $n)))
  | `([scheme_stmt| (set! $x (vector-ref $v $i))]) =>
    `(Stmt.op (Op.read (scheme_var% $x) (scheme_var% $v) (scheme_var% $i)))
  | `([scheme_stmt| (set! $x (vector-length $v))]) =>
    `(Stmt.op (Op.len (scheme_var% $x) (scheme_var% $v)))
  | `([scheme_stmt| (set! $x (vector->number $v))]) =>
    `(Stmt.op (Op.toNum (scheme_var% $x) (scheme_var% $v)))
  | `([scheme_stmt| (set! $x (number->vector $n))]) =>
    `(Stmt.op (Op.toBits (scheme_var% $x) (scheme_var% $n)))
  | `([scheme_stmt| (vector-set! $v $i $b)]) =>
    `(Stmt.op (Op.write (scheme_var% $v) (scheme_var% $i) (scheme_var% $b)))
  | `([scheme_stmt| (begin $ss*)]) => `([scheme_block| $ss*])
  | `([scheme_stmt| (if $c $t $e)]) => `(Stmt.ite [scheme_cond| $c] [scheme_stmt| $t] [scheme_stmt| $e])
  | `([scheme_stmt| (when $c $ss*)]) => `(Stmt.ite [scheme_cond| $c] [scheme_block| $ss*] Stmt.skip)
  | `([scheme_stmt| (while $c $ss*)]) => `(Stmt.loop [scheme_cond| $c] [scheme_block| $ss*])
  | `([scheme_stmt| ($piece:ident)]) => `(($piece : Stmt))

macro_rules
  | `([scheme| (define ($_:ident $x:ident) $ss:scheme_stmt* $r:ident)]) =>
    `(({ input := scheme_var% $x, body := [scheme_block| $ss*], output := scheme_var% $r } : Scheme))
  | `([scheme| $s:scheme_stmt]) => `([scheme_stmt| $s])


end BetterBound.Lang
