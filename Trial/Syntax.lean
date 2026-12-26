import Lean
import Trial.Scheme
/-!
# Reading a program from its text
-/
namespace Steps.Reader
open Lean Elab Term Command Meta

inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Inhabited

partial def SExp.show : SExp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map SExp.show) ++ ")"

def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut comment := false
  for c in s.toList do
    if comment then
      if c == '\n' then comment := false
    else if c == ';' || c == '(' || c == ')' || c.isWhitespace then
      if !cur.isEmpty then out := out.push cur; cur := ""
      if c == ';' then comment := true
      if c == '(' || c == ')' then out := out.push (String.singleton c)
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out.toList

partial def parse : List String → Except String (List SExp × List String)
  | [] => .ok ([], [])
  | ")" :: rest => .ok ([], ")" :: rest)
  | "(" :: rest => do
    let (xs, rest) ← parse rest
    match rest with
    | ")" :: rest => let (ys, rest) ← parse rest; .ok (.list xs :: ys, rest)
    | _ => .error "a '(' is never closed"
  | t :: rest => do let (ys, rest) ← parse rest; .ok (.atom t :: ys, rest)

def number? (s : String) : Option Int :=
  let ds := if s.startsWith "-" then (s.drop 1).toString else s
  if !ds.isEmpty && ds.all Char.isDigit then s.toInt? else none

mutual
partial def expr (procs names : List String) : SExp → Except String Expr
  | .atom "#t" => .ok (.bool true)
  | .atom "#f" => .ok (.bool false)
  | .atom s => match number? s, names.idxOf? s with
    | some n, _ => .ok (.int n)
    | none, some i => .ok (.var i)
    | none, none => .error s!"'{s}' is not a name in scope"
  | .list [.atom "if", c, t, e] => return .ite (← expr procs names c) (← expr procs names t) (← expr procs names e)
  | .list [.atom "if", c, t] => return .ifThen (← expr procs names c) (← expr procs names t)
  | .list (.atom "let*" :: .list bs :: body) => binds procs names bs body
  | .list (.atom "begin" :: es) => return .begin (← es.mapM (expr procs names))
  | .list (.atom f :: es) => do
    let args ← es.mapM (expr procs names)
    match Op.all.find? (·.name == f), procs.idxOf? f with
    | some o, _ => return .op o args
    | none, some i => return .call i args
    | none, none => .error s!"'{f}' is not an operation, and not a procedure defined above"
  | e => .error s!"not an expression: {e.show}"
partial def binds (procs names : List String) (bs body : List SExp) : Except String Expr :=
  match bs with
  | [] => forms procs names body
  | .list [.atom x, e] :: bs => return .bind x (← expr procs names e) (← binds procs (names ++ [x]) bs body)
  | b :: _ => .error s!"let* gives a value to a name, as in (x 5), not {b.show}"
partial def forms (procs names : List String) : List SExp → Except String Expr
  | [e] => expr procs names e
  | es => return .begin (← es.mapM (expr procs names))
end

def read (s : String) : Except String Program := do
  let (sxs, rest) ← parse (tokens s)
  unless rest.isEmpty do throw "there is a ')' too many"
  let mut p : Program := []
  for sx in sxs do
    let .list (.atom "define" :: .list (.atom f :: ps) :: body) := sx
      | throw s!"a program is a list of (define (name parameter ...) body), not {sx.show}"
    let params ← ps.mapM fun | .atom s => .ok s | e => .error s!"not a name: {e.show}"
    let e ← (forms (p.map (·.name) ++ [f]) params body).mapError (s!"in '{f}': " ++ ·)
    p := p ++ [⟨f, params, e⟩]
  unless p.valid do throw "the program breaks a rule"
  return p

deriving instance ToExpr for Op
deriving instance ToExpr for Steps.Expr
deriving instance ToExpr for Proc

/-- A program written as text. -/
syntax (name := schemeLit) "scheme!" str : term
@[term_elab schemeLit] def elabScheme : TermElab := fun stx _ => do
  match read (stx[1].isStrLit?.getD "") with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] e

end Steps.Reader
