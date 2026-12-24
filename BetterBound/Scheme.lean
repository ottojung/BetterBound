import BetterBound.Lang

/-!
# Programs in a subset of R5RS Scheme

A submitted program is one R5RS procedure definition (`$id-4920615387310264`,
`$id-6966121681236641`, `$id-7898163575432824`, `$id-1741460222997302`):

```
(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define (scan)
    (if (not (= pos n))
        (begin
          ...
          (scan))))
  (scan)
  result)
```

Its parts, in the order R5RS wants them:

* The procedure's name and its one parameter, the input. The input is in
  register 0 when the run starts.
* Variable definitions `(define x e)`. Each costs what computing `e` costs: one
  step for a literal or a variable. R5RS evaluates them like `letrec`, so `e` may
  only use the input, never another variable defined here.
* Inner procedures `(define (f p ...) form ...)`. A procedure calls only
  procedures defined before it, except that it may call itself in tail position:
  as the last step of a path through its body, in any branch of its `if`s. A
  path that does not call itself ends the procedure, so a loop can stop early.
  Every call of itself is a tail call and needs no stack: it stores the
  arguments and jumps back to the top (`Lang.Stmt.fix` and `again`). A procedure
  whose top `if` calls itself at the end of one branch, and nowhere else, is
  translated as a `while` loop instead, which costs the same.
* The body's forms, then the variable that holds the answer. At the end the
  answer is copied into register 0, which the problem reads, unless the answer is
  the input variable itself.

Every variable is one register, numbered in the order of `vars`, the input
first. A procedure's parameters are registers too: a call stores each argument
in its parameter, then runs the procedure's statements in place. A call costs
exactly those stores and statements; defining a procedure costs nothing.

`Program.valid` checks every rule that keeps the program valid R5RS, and
`Program.render` prints it as R5RS text. `vector->number` and `number->vector`
are not R5RS; `prelude` defines them in R5RS, so prelude and program together
run in an ordinary R5RS Scheme. CI checks that they give the same answers there
as on the machine.
-/

namespace BetterBound.Scheme

open BetterBound BetterBound.Lang

/-- A variable: its position in `Program.vars`, which is also its register. -/
abbrev Var := Nat

/-- What `define` or `set!` can store, and what an argument can be. -/
inductive Expr where
  /-- A literal number, 0 or more. -/
  | lit (n : Nat)
  /-- Another variable's value. -/
  | var (x : Var)
  /-- `(+ x k)`. -/
  | add (x : Var) (k : Nat)
  /-- `(- x k)`. -/
  | sub (x : Var) (k : Nat)
  /-- `(make-vector n 0)`. -/
  | makeVector (n : Var)
  /-- `(vector-ref v i)`. -/
  | vectorRef (v i : Var)
  /-- `(vector-length v)`. -/
  | vectorLength (v : Var)
  /-- `(vector->number v)`. -/
  | toNumber (v : Var)
  /-- `(number->vector n)`. -/
  | toVector (n : Var)
  deriving DecidableEq, Repr

/-- An `if` test. -/
inductive Test where
  /-- `(= a b)`. -/
  | eq (a b : Var)
  /-- `(not (= a b))`. -/
  | ne (a b : Var)
  deriving DecidableEq, Repr

/-- A form in a body. -/
inductive Form where
  /-- `(set! x e)`. -/
  | set (x : Var) (e : Expr)
  /-- `(vector-set! v i b)`. -/
  | vectorSet (v i b : Var)
  /-- `a` then `b`; a chain of these is written `(begin a b ...)`. -/
  | seq (a b : Form)
  /-- `(if c t e)`. -/
  | ite (c : Test) (t e : Form)
  /-- `(if c t)`, with no other branch. -/
  | ifThen (c : Test) (t : Form)
  /-- `(f arg ...)`: a call of the inner procedure at position `f`. -/
  | call (f : Nat) (args : List Expr)
  deriving DecidableEq, Repr

/-- An inner procedure `(define (name param ...) body)`. -/
structure Fn where
  name : String
  params : List Var
  body : Form
  deriving DecidableEq, Repr

/-- A whole program `(define (name input) defs ... fns ... body ... result)`. -/
structure Program where
  /-- The procedure's name. -/
  name : String
  /-- The names of all variables, the input first. A variable's position here is
  its register. -/
  vars : List String
  /-- The variable definitions `(define x e)`, in order. -/
  defs : List (Var × Expr)
  /-- The inner procedures, in order. -/
  fns : List Fn
  /-- The body's forms. -/
  body : List Form
  /-- The variable whose value is the answer. -/
  result : Var
  deriving DecidableEq, Repr

/-! ## Translation into the structured language -/

/-- `x` changed by `k` steps of `inc` or `dec`. -/
def bump (x : Var) (k : Nat) (up : Bool) : Stmt :=
  let o := if up then Op.inc x else Op.dec x
  if k = 1 then .op o else Stmt.rep k (.op o)

/-- Store the value of `e` in `x`. -/
def Expr.store (x : Var) : Expr → Stmt
  | .lit n => .op (.const x n)
  | .var y => .op (.copy x y)
  | .add y k => if x = y then bump x k true else .seq (.op (.copy x y)) (bump x k true)
  | .sub y k => if x = y then bump x k false else .seq (.op (.copy x y)) (bump x k false)
  | .makeVector n => .op (.mkvec x n)
  | .vectorRef v i => .op (.read x v i)
  | .vectorLength v => .op (.len x v)
  | .toNumber v => .op (.toNum x v)
  | .toVector n => .op (.toBits x n)

/-- Store each argument in its parameter, in order. -/
def stores : List Var → List Expr → List Stmt
  | p :: ps, e :: es => e.store p :: stores ps es
  | _, _ => []

def Test.cond : Test → Cond
  | .eq a b => .eq a b
  | .ne a b => .ne a b

def Test.negate : Test → Test
  | .eq a b => .ne a b
  | .ne a b => .eq a b

/-- A compiled procedure: its parameters and its statement. -/
abbrev Compiled := List (List Var × Stmt)

/-- A form's statement, given the procedures compiled so far. A call stores its
arguments and puts the procedure's statement in place. -/
def Form.toStmt (env : Compiled) : Form → Stmt
  | .set x e => e.store x
  | .vectorSet v i b => .op (.write v i b)
  | .seq a b => .seq (a.toStmt env) (b.toStmt env)
  | .ite c t e => .ite c.cond (t.toStmt env) (e.toStmt env)
  | .ifThen c t => .ite c.cond (t.toStmt env) .skip
  | .call f args =>
    match env[f]? with
    | some (ps, s) => Stmt.block (stores ps args ++ [s])
    | none => .skip

/-- Whether a form calls the procedure at position `f` anywhere. -/
def Form.calls (f : Nat) : Form → Bool
  | .set _ _ | .vectorSet _ _ _ => false
  | .seq a b => a.calls f || b.calls f
  | .ite _ t e => t.calls f || e.calls f
  | .ifThen _ t => t.calls f
  | .call g _ => g == f

/-- If a form ends with a call of `f`, the forms before that call and the
call's arguments. -/
def Form.endCall (f : Nat) : Form → Option (Option Form × List Expr)
  | .call g args => if g = f then some (none, args) else none
  | .seq a b =>
    match b.endCall f with
    | some (none, args) => some (some a, args)
    | some (some b', args) => some (some (.seq a b'), args)
    | none => none
  | _ => none

/-- A loop's round: the forms before the call to itself, then storing the
call's arguments in the parameters. -/
def round (env : Compiled) (ps : List Var) (pre : Option Form) (args : List Expr) : Stmt :=
  Stmt.block ((match pre with | some f => [f.toStmt env] | none => []) ++ stores ps args)

/-- A form of a procedure that calls itself, with every call of itself (all in
tail position) turned into storing the arguments and `again`. -/
def Form.toTail (env : Compiled) (self : Nat) (ps : List Var) : Form → Stmt
  | .call f args =>
    if f = self then Stmt.block (stores ps args ++ [.again]) else (Form.call f args).toStmt env
  | .seq a b => .seq (a.toStmt env) (b.toTail env self ps)
  | .ite c t e => .ite c.cond (t.toTail env self ps) (e.toTail env self ps)
  | .ifThen c t => .ite c.cond (t.toTail env self ps) .skip
  | f => f.toStmt env

/-- The statement of the procedure at position `self`. A procedure whose top `if`
calls itself at the end of one branch, and nowhere else, becomes a `while` loop.
Any other procedure that calls itself becomes `fix`, with `again` for each call
of itself. A procedure that does not call itself becomes its body's statement. -/
def Fn.compile (env : Compiled) (self : Nat) (f : Fn) : Stmt :=
  let general := if f.body.calls self then .fix (f.body.toTail env self f.params)
    else f.body.toStmt env
  match f.body with
  | .ifThen c t =>
    match t.endCall self with
    | some (pre, args) =>
      if (pre.map (·.calls self)).getD false then general
      else .loop c.cond (round env f.params pre args)
    | none => general
  | .ite c t e =>
    match t.endCall self, e.endCall self with
    | some (pre, args), _ =>
      if (pre.map (·.calls self)).getD false || e.calls self then general
      else .seq (.loop c.cond (round env f.params pre args)) (e.toStmt env)
    | none, some (pre, args) =>
      if (pre.map (·.calls self)).getD false || t.calls self then general
      else .seq (.loop c.negate.cond (round env f.params pre args)) (t.toStmt env)
    | none, none => general
  | _ => general

/-- Compile the procedures in order; each sees only the ones before it. -/
def compileFns : List Fn → Compiled → Compiled
  | [], env => env
  | f :: fs, env => compileFns fs (env ++ [(f.params, f.compile env env.length)])

/-- The procedures, compiled. -/
def Program.env (p : Program) : Compiled := compileFns p.fns []

/-- The statement the whole program runs: the definitions, the body, then
copying the answer into register 0. -/
def Program.main (p : Program) : Stmt :=
  let s := Stmt.block (p.defs.map (fun d => d.2.store d.1) ++ p.body.map (·.toStmt p.env))
  if p.result = 0 then s else .seq s (.op (.copy 0 p.result))

/-- The machine code of a program: its main statement, then `halt`. -/
def Program.code (p : Program) : BetterBound.Program := Lang.program p.main

/-- Running a whole program: if its main statement goes from `s` to `t`, the
machine code halts from `s` with the data of `t`, one step later for `halt`. -/
theorem Program.run {p : Program} {s t : State} (h : Big p.main s t) (hpc : s.pc = 0)
    (hs : s.status = .running) :
    ∃ n, (BetterBound.run p.code n s).status = .halted ∧
      (BetterBound.run p.code n s).steps = t.steps + 1 ∧
      (BetterBound.run p.code n s).regs = t.regs ∧
      (BetterBound.run p.code n s).heap = t.heap :=
  program_run h hpc hs

/-! ## The rules that keep a program valid R5RS -/

/-- Names that are R5RS syntax or standard procedures, or that the prelude
defines, so no program may use them for its own variables or procedures. -/
def reserved : List String :=
  ["define", "set!", "if", "begin", "not", "lambda", "let", "let*", "letrec", "do",
   "cond", "case", "and", "or", "else", "quote", "quasiquote", "unquote",
   "unquote-splicing", "delay", "define-syntax", "let-syntax", "letrec-syntax",
   "syntax-rules", "make-vector", "vector-ref", "vector-set!", "vector-length",
   "vector", "vector?", "vector-fill!", "vector->list", "list->vector",
   "vector->number", "number->vector", "+", "-", "*", "/", "=", "<", ">", "<=",
   ">=", "quotient", "remainder", "modulo", "abs", "min", "max", "zero?",
   "number?", "integer?", "eq?", "eqv?", "equal?", "list", "car", "cdr", "cons",
   "null?", "pair?", "length", "append", "reverse", "display", "write", "newline",
   "error", "apply", "map", "for-each", "call-with-current-continuation",
   "values", "call-with-values", "dynamic-wind", "eval", "exit", "load"]

/-- A name is lowercase letters, digits and `-`, starts with a letter, may end in
`?` or `!`, is at most 40 characters and is not reserved. Lowercase only, because
R5RS does not tell `Pos` from `pos`. -/
def validName (s : String) : Bool :=
  let cs := s.toList
  let body := if cs.getLast? = some '?' || cs.getLast? = some '!' then cs.dropLast else cs
  match cs with
  | c :: _ =>
    ('a' ≤ c && c ≤ 'z') && cs.length ≤ 40 &&
      body.all (fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-') &&
      !reserved.contains s
  | [] => false

/-- The variables an expression reads. -/
def Expr.reads : Expr → List Var
  | .lit _ => []
  | .var x | .add x _ | .sub x _ | .makeVector x | .vectorLength x | .toNumber x
  | .toVector x => [x]
  | .vectorRef v i => [v, i]

/-- The variables a test reads. -/
def Test.reads : Test → List Var
  | .eq a b | .ne a b => [a, b]

/-- Whether a list has no repeats. -/
def distinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: as => !as.contains a && distinct as

/-- The arguments of a call fit the procedure: one per parameter, all reading
only variables in scope, and argument `k` reads none of parameters `0 … k-1`,
which the call has already overwritten when it computes argument `k`. -/
def argsOk (scope : List Var) (ps : List Var) (args : List Expr) : Bool :=
  ps.length == args.length &&
  args.all (fun e => e.reads.all scope.contains) &&
  (List.range args.length).all fun k =>
    ((args.getD k (.lit 0)).reads.all fun x => !(ps.take k).contains x)

/-- A form uses only variables in `scope` and only procedures `f` with
`ok f`. -/
def Form.ok (fns : List Fn) (scope : List Var) (ok : Nat → Bool) : Form → Bool
  | .set x e => scope.contains x && e.reads.all scope.contains
  | .vectorSet v i b => [v, i, b].all scope.contains
  | .seq a b => a.ok fns scope ok && b.ok fns scope ok
  | .ite c t e => c.reads.all scope.contains && t.ok fns scope ok && e.ok fns scope ok
  | .ifThen c t => c.reads.all scope.contains && t.ok fns scope ok
  | .call f args =>
    ok f && match fns[f]? with
      | some fn => argsOk scope fn.params args
      | none => false

/-- A form in tail position of the procedure at position `self`: it may call that
procedure, but only as its last step, and calls only procedures before it
anywhere else. -/
def Form.tailOk (fns : List Fn) (scope : List Var) (self : Nat) : Form → Bool
  | .seq a b => a.ok fns scope (fun g => decide (g < self)) && b.tailOk fns scope self
  | .ite c t e =>
    c.reads.all scope.contains && t.tailOk fns scope self && e.tailOk fns scope self
  | .ifThen c t => c.reads.all scope.contains && t.tailOk fns scope self
  | f => f.ok fns scope (fun g => decide (g ≤ self))

/-- A procedure's body is valid: it calls only procedures before it, and calls
itself only in tail position, as the last step of a path through its body. So a
call of itself never needs a stack. -/
def Fn.ok (fns : List Fn) (scope : List Var) (self : Nat) (f : Fn) : Bool :=
  f.body.tailOk fns (scope ++ f.params) self

/-- Every rule that keeps the program valid R5RS that runs as the machine code
does. -/
def Program.valid (p : Program) : Bool :=
  let names := p.name :: p.vars ++ p.fns.map (·.name)
  let params := p.fns.flatMap (·.params)
  let defined := p.defs.map (·.1)
  let scope := 0 :: defined
  names.all validName && distinct names && !p.vars.isEmpty &&
  -- every variable is the input, defined once, or a parameter of one procedure
  distinct (defined ++ params) && !(defined ++ params).contains 0 &&
  (List.range p.vars.length).all (fun x => x == 0 || (defined ++ params).contains x) &&
  (defined ++ params).all (· < p.vars.length) &&
  -- a definition's value uses only the input, as R5RS's `letrec` requires
  p.defs.all (fun d => d.2.reads.all (· == 0)) &&
  (List.range p.fns.length).all (fun i =>
    match p.fns[i]? with
    | some f => f.ok p.fns scope i
    | none => false) &&
  p.body.all (·.ok p.fns scope (fun f => decide (f < p.fns.length))) &&
  scope.contains p.result

/-! ## Printing as R5RS -/

/-- The name of a variable. -/
def Program.var (p : Program) (x : Var) : String := p.vars.getD x s!"v{x}"

def Program.expr (p : Program) : Expr → String
  | .lit n => toString n
  | .var x => p.var x
  | .add x k => s!"(+ {p.var x} {k})"
  | .sub x k => s!"(- {p.var x} {k})"
  | .makeVector n => s!"(make-vector {p.var n} 0)"
  | .vectorRef v i => s!"(vector-ref {p.var v} {p.var i})"
  | .vectorLength v => s!"(vector-length {p.var v})"
  | .toNumber v => s!"(vector->number {p.var v})"
  | .toVector n => s!"(number->vector {p.var n})"

def Program.test (p : Program) : Test → String
  | .eq a b => s!"(= {p.var a} {p.var b})"
  | .ne a b => s!"(not (= {p.var a} {p.var b}))"

/-- A new line indented by `n` spaces. -/
def pad (n : Nat) : String := "\n" ++ "".pushn ' ' n

/-- A form as R5RS text. Inside a `begin` (or a procedure body), `items` is true:
each form then starts on its own line, indented by `ind`, and a chain of `seq`
is spread out as items rather than wrapped in a `begin` of its own. -/
def Program.fmt (p : Program) (ind : Nat) (items : Bool) : Form → String
  | .seq a b =>
    if items then p.fmt ind true a ++ p.fmt ind true b
    else "(begin" ++ p.fmt (ind + 2) true a ++ p.fmt (ind + 2) true b ++ ")"
  | .set x e => (if items then pad ind else "") ++ s!"(set! {p.var x} {p.expr e})"
  | .vectorSet v i b =>
    (if items then pad ind else "") ++ s!"(vector-set! {p.var v} {p.var i} {p.var b})"
  | .ite c t e =>
    (if items then pad ind else "") ++ s!"(if {p.test c}" ++ pad (ind + 4) ++
      p.fmt (ind + 4) false t ++ pad (ind + 4) ++ p.fmt (ind + 4) false e ++ ")"
  | .ifThen c t =>
    (if items then pad ind else "") ++ s!"(if {p.test c}" ++ pad (ind + 4) ++
      p.fmt (ind + 4) false t ++ ")"
  | .call f args =>
    let name := (p.fns[f]?.map (·.name)).getD s!"f{f}"
    (if items then pad ind else "") ++ "(" ++ name ++
      (args.map fun e => " " ++ p.expr e).foldl (· ++ ·) "" ++ ")"

/-- The whole program as R5RS text. -/
def Program.render (p : Program) : String :=
  let defs := p.defs.map fun d => pad 2 ++ s!"(define {p.var d.1} {p.expr d.2})"
  let fns := p.fns.map fun f =>
    pad 2 ++ "(define (" ++ f.name ++ (f.params.map fun x => " " ++ p.var x).foldl (· ++ ·) "" ++
      ")" ++ p.fmt 4 true f.body ++ ")"
  let body := p.body.map (p.fmt 2 true)
  "(define (" ++ p.name ++ " " ++ p.var 0 ++ ")" ++
    (defs ++ fns ++ body).foldl (· ++ ·) "" ++ pad 2 ++ p.var p.result ++ ")\n"

/-- `vector->number` and `number->vector` in R5RS, for running a program in an
ordinary Scheme. Cell 0 holds the least significant binary digit. Converting a
negative number is an error, as on the machine; R5RS has no `error` procedure,
so the prelude stops by reading past the end of an empty vector. -/
def prelude : String := "(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1) (+ (* 2 n) (vector-ref v i))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) 0)
      (let ((v (make-vector (let count ((m n) (k 0))
                               (if (= m 0) k (count (quotient m 2) (+ k 1))))
                             0)))
        (let fill ((m n) (i 0))
          (if (= m 0)
              v
              (begin
                (vector-set! v i (remainder m 2))
                (fill (quotient m 2) (+ i 1))))))))
"

/-- A program as a file that an ordinary R5RS Scheme runs: a comment saying what
it is, the prelude, then the program. `title` is the comment's first lines,
without `;`. `input` is an input and `answer` what the program prints for it. -/
def Program.file (p : Program) (title : List String) (input answer : String) : String :=
  String.join (title.map (fun l => "; " ++ l ++ "\n")) ++
  ";\n" ++
  "; This file runs in any R5RS Scheme. vector->number and number->vector are not\n" ++
  "; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a\n" ++
  "; number's bits go least significant first. To run the program, call it on\n" ++
  "; its input. For example, this prints " ++ answer ++ ":\n" ++
  ";   (write (" ++ p.name ++ " " ++ input ++ "))\n\n" ++
  prelude ++ "\n" ++ p.render ++ "\n"

end BetterBound.Scheme
