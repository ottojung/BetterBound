import BetterBound.Language
/-!
# What a program must look like
-/
namespace BetterBound

/-- What a procedure is known to do: whether it gives a value, and whether it may
write to a vector. -/
structure Info where
  value : Bool
  writes : Bool

mutual
/-- Whether an expression always gives a value: `vector-set!` and an `if` with one
branch do not. A procedure's call of itself is its last step, so its value is
that of the other ways out. -/
def Expr.value (g : List Info) : Expr → Bool
  | .op .vectorSet _ | .ifThen _ _ => false
  | .int _ | .bool _ | .var _ | .op _ _ => true
  | .call f _ => (g[f]?.map (·.value)).getD true
  | .ite _ t e => t.value g && e.value g
  | .bind _ _ b => b.value g
  | .begin es => lastValue g es
def lastValue (g : List Info) : List Expr → Bool
  | [] => false
  | [e] => e.value g
  | _ :: es => lastValue g es
end

mutual
/-- Whether an expression may write to a vector. -/
def Expr.writes (g : List Info) : Expr → Bool
  | .op .vectorSet _ => true
  | .int _ | .bool _ | .var _ => false
  | .op _ es | .begin es => anyWrites g es
  | .call f es => anyWrites g es || (g[f]?.map (·.writes)).getD false
  | .ite c t e => c.writes g || t.writes g || e.writes g
  | .ifThen c t => c.writes g || t.writes g
  | .bind _ e b => e.writes g || b.writes g
def anyWrites (g : List Info) : List Expr → Bool
  | [] => false
  | e :: es => e.writes g || anyWrites g es
end

/-- What is known about each procedure, from the first to the last. -/
def Program.infos (p : Program) : List Info :=
  p.foldl (fun g f => g ++ [⟨f.body.value g, f.body.writes g⟩]) []

def reserved : List String :=
  ["define", "if", "let*", "begin", "+", "-", "=", "<", "make-vector", "vector", "vector-ref",
   "vector-set!", "vector-length", "vector->number", "number->vector",
   "quote", "lambda", "set!", "let", "letrec", "cond", "case", "and", "or", "not", "do", "delay",
   "quasiquote", "unquote", "unquote-splicing", "else", "=>", "define-syntax", "let-syntax",
   "letrec-syntax", "syntax-rules",
   -- used by the definitions of `number->vector` and `vector->number`
   "quotient", "remainder", "eq?"]

/-- Lowercase letters, digits and `-`, starting with a letter; it may end in `?` or `!`. -/
def validName (s : String) : Bool :=
  let cs := s.toList
  let body := if cs.getLast? = some '?' || cs.getLast? = some '!' then cs.dropLast else cs
  match cs with
  | c :: _ => ('a' ≤ c && c ≤ 'z') && cs.length ≤ 40 &&
      body.all (fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-') &&
      !reserved.contains s
  | [] => false

/-- Whether an operation takes `n` arguments. -/
def Op.takes (o : Op) (n : Nat) : Bool :=
  match o with
  | .vector => true
  | .vectorLength | .toNumber | .toVector => n == 1
  | .vectorSet => n == 3
  | _ => n == 2

mutual
/-- The rules, for an expression in procedure number `self`, where `names` are in
scope. `last` says that it is the last step of the procedure. -/
def Expr.ok (p : Program) (g : List Info) (self : Nat) (names : List String) (last : Bool) :
    Expr → Bool
  | .int _ | .bool _ => true
  | .var x => x < names.length
  | .op o es => o.takes es.length && argsOk p g self names es
  | .call f es => argsOk p g self names es && (f < self || (last && f == self)) &&
      (p[f]?.map (·.params.length)) == some es.length
  | .ite c t e => c.value g && c.ok p g self names false && t.ok p g self names last &&
      e.ok p g self names last
  | .ifThen c t => c.value g && c.ok p g self names false && t.ok p g self names last
  | .bind x e b => e.value g && e.ok p g self names false && validName x && !names.contains x &&
      !(p.map (·.name)).contains x &&
      b.ok p g self (names ++ [x]) last
  | .begin es => formsOk p g self names last es
/-- Arguments give values and write to nothing. -/
def argsOk (p : Program) (g : List Info) (self : Nat) (names : List String) : List Expr → Bool
  | [] => true
  | e :: es => e.value g && !e.writes g && e.ok p g self names false && argsOk p g self names es
def formsOk (p : Program) (g : List Info) (self : Nat) (names : List String) (last : Bool) :
    List Expr → Bool
  | [] => false
  | [e] => e.ok p g self names last
  | e :: es => e.ok p g self names false && formsOk p g self names last es
end

def distinct : List String → Bool
  | [] => true
  | a :: as => !as.contains a && distinct as

/-- The rules for a whole program. -/
def Program.valid (p : Program) : Bool :=
  let g := p.infos
  let procs := p.map (·.name)
  distinct procs && procs.all validName &&
  (List.range p.length).all (fun i => match p[i]? with
    | some f => f.params.all validName && distinct (procs ++ f.params) &&
        f.body.ok p g i (f.params) true
    | none => false) &&
  match p.getLast?, g.getLast? with
  | some _, some i => i.value
  | _, _ => false

mutual
/-- The number of words: every name, number and operation counts one, and a number
one more for each binary digit after its first. -/
def Expr.size : Expr → Nat
  | .int n => 1 + Nat.log2 n.natAbs
  | .bool _ | .var _ => 1
  | .op _ es | .call _ es | .begin es => 1 + sizes es
  | .ite c t e => 1 + c.size + t.size + e.size
  | .ifThen c t => 1 + c.size + t.size
  | .bind _ e b => 1 + e.size + b.size
def sizes : List Expr → Nat
  | [] => 0
  | e :: es => e.size + sizes es
end

def Program.size (p : Program) : Nat :=
  (p.map fun f => 1 + f.params.length + f.body.size).sum

/-- What an operation is called in a program. -/
def Op.name : Op → String
  | .add => "+" | .sub => "-" | .eq => "=" | .lt => "<" | .makeVector => "make-vector"
  | .vector => "vector" | .vectorRef => "vector-ref" | .vectorSet => "vector-set!"
  | .vectorLength => "vector-length" | .toNumber => "vector->number" | .toVector => "number->vector"

def Op.all : List Op := [.add, .sub, .eq, .lt, .makeVector, .vector, .vectorRef, .vectorSet,
  .vectorLength, .toNumber, .toVector]

end BetterBound
