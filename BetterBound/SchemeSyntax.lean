import Lean
import BetterBound.Scheme

/-!
# Reading a program from its R5RS text

`scheme! "(define (f x) ...)"` reads the text of a program, checks it against
the rules of `BetterBound.Scheme`, and gives the `Scheme.Program` it stands for.
A program that breaks a rule is an error that says which rule.

```
def program : Scheme.Program := scheme! "
(define (contains-one bits)
  ...
  result)"
```

Comments start with `;` and run to the end of the line.
-/

namespace BetterBound.Scheme.Reader

open Lean Elab Term Meta

/-- An s-expression. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Inhabited, Repr

partial def SExp.show : SExp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map SExp.show) ++ ")"

/-- Split the text into `(`, `)` and atoms, dropping spaces and comments. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut comment := false
  for c in s.toList do
    if comment then
      if c == '\n' then comment := false
    else if c == ';' then
      if !cur.isEmpty then out := out.push cur; cur := ""
      comment := true
    else if c == '(' || c == ')' then
      if !cur.isEmpty then out := out.push cur; cur := ""
      out := out.push (String.singleton c)
    else if c.isWhitespace then
      if !cur.isEmpty then out := out.push cur; cur := ""
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- Read s-expressions from tokens. -/
partial def parse : List String → Except String (List SExp × List String)
  | [] => .ok ([], [])
  | ")" :: rest => .ok ([], ")" :: rest)
  | "(" :: rest => do
    let (xs, rest) ← parse rest
    match rest with
    | ")" :: rest =>
      let (ys, rest) ← parse rest
      .ok (.list xs :: ys, rest)
    | _ => .error "a '(' is never closed"
  | t :: rest => do
    let (ys, rest) ← parse rest
    .ok (.atom t :: ys, rest)

/-- The state of reading one program: the names seen so far. -/
structure Names where
  vars : Array String := #[]
  fns : Array String := #[]
  fnParams : Array (List Var) := #[]

abbrev M := StateT Names (Except String)

def isNum (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- The variable a name stands for, if it is in `scope`. -/
def var (scope : List Var) (s : String) : M Var := do
  let n ← get
  match n.vars.toList.idxOf? s with
  | some i =>
    if scope.contains i then return i
    else throw s!"'{s}' cannot be used here: it is a parameter of another procedure"
  | none => throw s!"'{s}' is not a defined variable"

def lit (s : String) : M Nat :=
  if isNum s then return s.toNat! else throw s!"'{s}' should be a number written with digits"

/-- The number that an addition or subtraction moves by. -/
def move (s : String) : M Nat := do
  let k ← lit s
  if k = 0 then throw s!"adding or subtracting {s} does nothing, so leave it out" else return k

def expr (scope : List Var) : SExp → M Expr
  | .atom s => if isNum s then return .lit s.toNat! else return .var (← var scope s)
  | .list [.atom "+", .atom x, .atom k] => return .add (← var scope x) (← move k)
  | .list [.atom "-", .atom x, .atom k] => return .sub (← var scope x) (← move k)
  | .list [.atom "make-vector", .atom n, .atom "0"] => return .makeVector (← var scope n)
  | .list [.atom "vector-ref", .atom v, .atom i] => return .vectorRef (← var scope v) (← var scope i)
  | .list [.atom "vector-length", .atom v] => return .vectorLength (← var scope v)
  | .list [.atom "vector->number", .atom v] => return .toNumber (← var scope v)
  | .list [.atom "number->vector", .atom n] => return .toVector (← var scope n)
  | e => throw s!"not a value this language has: {e.show}. A value is a number, a variable, \
      (+ x k), (- x k), (make-vector n 0), (vector-ref v i), (vector-length v), \
      (vector->number v) or (number->vector n), where every argument is a variable \
      except the k and the 0"

def test (scope : List Var) : SExp → M Test
  | .list [.atom "=", .atom a, .atom b] => return .eq (← var scope a) (← var scope b)
  | .list [.atom "not", .list [.atom "=", .atom a, .atom b]] =>
    return .ne (← var scope a) (← var scope b)
  | e => throw s!"not a test this language has: {e.show}. A test is (= a b) or \
      (not (= a b)) of two variables"

/-- A chain of forms as one form. -/
def chain : List Form → Option Form
  | [] => none
  | [f] => some f
  | f :: fs => (chain fs).map (.seq f)

/-- Read a form. `self` is the procedure being defined, which may call itself. -/
partial def form (scope : List Var) (self : Option Nat) : SExp → M Form
  | .list [.atom "set!", .atom x, e] => return .set (← var scope x) (← expr scope e)
  | .list [.atom "vector-set!", .atom v, .atom i, .atom b] =>
    return .vectorSet (← var scope v) (← var scope i) (← var scope b)
  | .list (.atom "begin" :: fs) => do
    match chain (← fs.mapM (form scope self)) with
    | some f => return f
    | none => throw "(begin) needs at least one form inside"
  | .list [.atom "if", c, t, e] =>
    return .ite (← test scope c) (← form scope self t) (← form scope self e)
  | .list [.atom "if", c, t] => return .ifThen (← test scope c) (← form scope self t)
  | .list (.atom f :: args) => do
    let n ← get
    match n.fns.toList.idxOf? f with
    | some i => return .call i (← args.mapM (expr scope))
    | none =>
      if self.isSome && (n.fns.size == self.get!) then
        throw s!"'{f}' calls itself; that is only allowed as the last step of a branch"
      else throw s!"'{f}' is not a procedure defined before this point"
  | e => throw s!"not a form this language has: {e.show}"

/-- Read a whole program. -/
def program (sx : SExp) : M Program := do
  match sx with
  | .list (.atom "define" :: .list [.atom name, .atom input] :: items) =>
    modify fun n => { n with vars := n.vars.push input }
    -- definitions first, as R5RS wants, then the forms, then the answer
    let mut defs : Array (Var × Expr) := #[]
    let mut fns : Array Fn := #[]
    let mut rest := items
    let mut inFns := false
    repeat
      match rest with
      | .list [.atom "define", .atom x, e] :: more =>
        if inFns then throw s!"define '{x}' before the procedures, so its value is ready"
        let v ← expr [0] e <|> throw s!"the value of '{x}' may only use the input \
          '{input}': R5RS defines these together, so they cannot use each other"
        modify fun n => { n with vars := n.vars.push x }
        defs := defs.push ((← get).vars.size - 1, v)
        rest := more
      | .list (.atom "define" :: .list (.atom f :: ps) :: body) :: more =>
        inFns := true
        let mut params := []
        for p in ps do
          match p with
          | .atom p =>
            modify fun n => { n with vars := n.vars.push p }
            params := params ++ [(← get).vars.size - 1]
          | _ => throw s!"the parameters of '{f}' must be names"
        let scope := 0 :: (defs.toList.map (·.1)) ++ params
        let self := (← get).fns.size
        -- the procedure may name itself while its body is read
        modify fun n => { n with fns := n.fns.push f, fnParams := n.fnParams.push params }
        let forms ← body.mapM (form scope (some self))
        let some b := chain forms | throw s!"'{f}' needs at least one form in its body"
        fns := fns.push { name := f, params, body := b }
        rest := more
      | _ => break
    let scope := 0 :: defs.toList.map (·.1)
    match rest.reverse with
    | .atom r :: forms =>
      let body ← forms.reverse.mapM (form scope none)
      let result ← var scope r
      let n ← get
      return { name, vars := n.vars.toList, defs := defs.toList, fns := fns.toList, body, result }
    | _ => throw "the program must end with the name of the variable that holds the answer"
  | _ => throw "a program is one (define (name input) ...)"

/-- Read and check a program from the tokens of its text. -/
def readTokens (ts : List String) : Except String Program := do
  let (sxs, rest) ← parse ts
  unless rest.isEmpty do throw "there is a ')' too many"
  let [sx] := sxs | throw "the text must hold exactly one (define (name input) ...)"
  let (p, _) ← (program sx).run {}
  unless p.valid do
    let names := p.name :: p.vars ++ p.fns.map (·.name)
    for n in names do
      unless validName n do
        throw s!"'{n}' cannot be a name here: names are lowercase letters, digits and '-', \
          start with a letter, may end in '?' or '!', and are not names R5RS or the \
          prelude already use"
    unless distinct names do
      throw "every variable and procedure needs its own name"
    let scope := 0 :: p.defs.map (·.1)
    for h : i in [0:p.fns.length] do
      let f := p.fns[i]
      unless f.ok p.fns scope i do
        throw s!"'{f.name}' breaks a rule: a procedure calls only procedures defined \
          before it, calls itself only as the last step of a branch (a tail call, which \
          needs no stack), and a call gives one argument per parameter, where no \
          argument uses a parameter that the same call sets before it"
    throw "the body breaks a rule: a call gives one argument per parameter, where no \
      argument uses a parameter that the same call sets before it"
  return p

/-- Read and check a program from its text. -/
def read (s : String) : Except String Program := readTokens (tokens s)

/-- Read and check a program from a file, which may start with the two definitions of
`prelude`, as the files on the website do. -/
def readFile (s : String) : Except String Program :=
  let ts := tokens s
  let pre := tokens prelude
  readTokens (if pre.isPrefixOf ts then ts.drop pre.length else ts)

deriving instance ToExpr for Expr
deriving instance ToExpr for Test
deriving instance ToExpr for Form
deriving instance ToExpr for Fn
deriving instance ToExpr for Program

/-- A program written as R5RS text. -/
syntax (name := schemeLit) "scheme!" str : term

@[term_elab schemeLit] def elabScheme : TermElab := fun stx _ => do
  let s := stx[1].isStrLit?.getD ""
  match read s with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] e

end BetterBound.Scheme.Reader
