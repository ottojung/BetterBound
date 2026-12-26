import Lean
import BetterBound.Text
/-!
# Reading a program from its text
-/
namespace BetterBound.Reader
open Lean Elab Term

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
  | .list (.atom "let*" :: .list [] :: _) => .error "let* has to give a value to at least one name"
  | .list (.atom "let*" :: .list bs :: body) => binds procs names bs body
  | .list (.atom "begin" :: es) => return .begin (← es.mapM (expr procs names))
  | .list (.atom f :: es) => do
    let args ← es.mapM (expr procs names)
    match Op.all.find? (·.name == f), procs.idxOf? f with
    | some o, _ => return .op o args
    | none, some i => return .call i args
    | none, none => .error s!"'{f}' is not an operation, and not a procedure defined above"
  | e => .error s!"not an expression: {e.flat}"
partial def binds (procs names : List String) (bs body : List SExp) : Except String Expr :=
  match bs with
  | [] => forms procs names body
  | .list [.atom x, e] :: bs => return .bind x (← expr procs names e) (← binds procs (names ++ [x]) bs body)
  | b :: _ => .error s!"let* gives a value to a name, as in (x 5), not {b.flat}"
partial def forms (procs names : List String) : List SExp → Except String Expr
  | [e] => expr procs names e
  | es => return .begin (← es.mapM (expr procs names))
end

/-! ## Saying which rule a program breaks

`Program.valid` decides. This only finds words for it. -/

partial def why (p : Program) (g : List Info) (self : Nat) (names : List String) (last : Bool) (e : Expr) :
    Except String Unit := do
  let show' (e : Expr) := (e.sexp (p.map (·.name)) names).flat
  let part (what : Unit → String) (e : Expr) : Except String Unit := do
    unless e.value g do throw s!"{show' e} has no value, but {what ()} needs one"
    why p g self names false e
  let arg (e e' : Expr) : Except String Unit := do
    part (fun _ => show' e) e'
    if e'.writes g then throw s!"{show' e'} may change a vector, so it cannot stand inside {show' e}. \
      Give its value a name with let* first"
  match e with
  | .int _ | .bool _ => return
  | .var x => unless x < names.length do throw "a name is not in scope"
  | .op o es =>
    unless o.takes es.length do throw s!"{o.name} does not take {es.length} arguments: {show' e}"
    es.forM (arg e)
  | .call f es =>
    let some h := p[f]? | throw "a procedure is missing"
    unless h.params.length == es.length do
      throw s!"{h.name} takes {h.params.length} arguments, not {es.length}: {show' e}"
    es.forM (arg e)
    unless f < self || (last && f == self) do
      throw s!"a procedure may call itself only as its last step: {show' e}"
  | .ite c t e' => part (fun _ => "the test of an if") c; why p g self names last t; why p g self names last e'
  | .ifThen c t => part (fun _ => "the test of an if") c; why p g self names last t
  | .bind x e' b =>
    part (fun _ => s!"the name {x}") e'
    unless validName x do throw s!"{x} cannot be used as a name"
    if names.contains x || (p.map (·.name)).contains x then throw s!"the name {x} is already taken"
    why p g self (names ++ [x]) last b
  | .begin es =>
    if es.isEmpty then throw "(begin) has nothing in it"
    es.dropLast.forM (why p g self names false)
    es.getLast?.forM (why p g self names last)

def whyNot (p : Program) : String :=
  let names := p.map (·.name)
  let found : Except String Unit := do
    if p.isEmpty then throw "there is no program"
    unless distinct names do throw "two procedures have the same name"
    for (f, i) in p.zipIdx do
      for x in f.name :: f.params do
        unless validName x do throw s!"{x} cannot be used as a name"
      unless distinct (names ++ f.params) do
        throw s!"in {f.name}, two parameters have the same name, or one is called like a procedure"
      (why p p.infos i f.params true f.body).mapError (s!"in {f.name}: " ++ ·)
    unless (p.infos.getLast?.map (·.value)).getD false do
      throw "the last procedure must always give back a value"
  match found with
  | .error e => e
  | .ok _ => "it breaks a rule of the language"

/-- What a program's text may hold, comments included: the characters of a plain keyboard. Others
can show people a program that is not the one that is read. -/
def plain (c : Char) : Bool := (' ' ≤ c && c ≤ '~') || c == '\n' || c == '\t'

/-- Read a program. The error says what is wrong. -/
def read (s : String) : Except String Program := do
  if let some c := (s.replace "\r\n" "\n").toList.find? (!plain ·) then
    throw s!"only plain letters, digits and signs (ASCII) may be used, also in comments, and this one is not: \
      character number {c.toNat}"
  let (sxs, rest) ← parse (tokens s)
  unless rest.isEmpty do throw "there is a ')' too many"
  let mut p : Program := []
  for sx in sxs do
    let .list (.atom "define" :: .list (.atom f :: ps) :: body) := sx
      | throw s!"a program is a list of (define (name parameter ...) body), not {sx.flat}"
    let params ← ps.mapM fun | .atom s => .ok s | e => .error s!"not a name: {e.flat}"
    let e ← (forms (p.map (·.name) ++ [f]) params body).mapError (s!"in '{f}': " ++ ·)
    p := p ++ [⟨f, params, e⟩]
  unless p.valid do throw (whyNot p)
  return p

deriving instance ToExpr for Op
deriving instance ToExpr for BetterBound.Expr
deriving instance ToExpr for Proc

/-- A program written as text. -/
syntax (name := schemeLit) "scheme!" str : term
@[term_elab schemeLit] def elabScheme : TermElab := fun stx _ => do
  match read (stx[1].isStrLit?.getD "") with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] e

/-- The program in a file, given by its path from the folder of the Lean file. -/
syntax (name := schemeFile) "scheme_file!" str : term
@[term_elab schemeFile] def elabSchemeFile : TermElab := fun stx _ => do
  let some name := stx[1].isStrLit? | throwUnsupportedSyntax
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let text ← try IO.FS.readFile (folder / name)
    catch _ => throwErrorAt stx[1] s!"there is no file {name} in {folder}"
  match read text with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] s!"{name}: {e}"

end BetterBound.Reader
