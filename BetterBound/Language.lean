/-!
# The language: values, programs, and what a run does and costs
-/
namespace BetterBound

/-- A value: a whole number, `#t` or `#f`, or a vector, by its position in the heap. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | vec (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The operations. -/
inductive Op where
  | add | sub | eq | lt
  | makeVector | vector | vectorRef | vectorSet | vectorLength
  | toNumber | toVector
  deriving DecidableEq, Repr

/-- An expression. A variable is its position among the variables in scope. -/
inductive Expr where
  | int (n : Int)
  | bool (b : Bool)
  | var (x : Nat)
  /-- `(o arg ...)` -/
  | op (o : Op) (args : List Expr)
  /-- `(f arg ...)`, a call of the procedure at position `f`. -/
  | call (f : Nat) (args : List Expr)
  | ite (c t e : Expr)
  /-- `(if c t)`, with no other branch. It has no value. -/
  | ifThen (c t : Expr)
  /-- `(let* ((x e)) body)`. The name is only for the text. -/
  | bind (x : String) (e body : Expr)
  | begin (es : List Expr)
  deriving Repr

/-- `(define (name param ...) body)`. -/
structure Proc where
  name : String
  params : List String
  body : Expr
  deriving Repr

/-- A program is a list of procedures. The last one takes the input. -/
abbrev Program := List Proc

/-- Everything a run changes: the cells of its vectors, and the steps so far. -/
structure State where
  heap : List (List Val)
  steps : Nat

def State.pay (s : State) (k : Nat) : State := ⟨s.heap, s.steps + k⟩

/-- The number that bits spell, the first being worth 1. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs

/-- The binary digits of `n`, the first being worth 1. -/
def toBits (n : Nat) : List Bool := go n n where
  go : Nat → Nat → List Bool
    | 0, _ => []
    | fuel + 1, n => if n = 0 then [] else (n % 2 = 1) :: go fuel (n / 2)

/-- The cells as `#t` and `#f`, if they all are. -/
def bools : List Val → Option (List Bool)
  | [] => some []
  | .bool b :: vs => (bools vs).map (b :: ·)
  | _ => none

/-- Put a new vector into the heap. Each cell costs one step. -/
def State.new (s : State) (cells : List Val) : Val × State :=
  (.vec s.heap.length, ⟨s.heap ++ [cells], s.steps + cells.length + 1⟩)

/-- The binary digits of the longest of three numbers after its first. -/
def longest (a b c : Int) : Nat := Nat.log2 (max (max a.natAbs b.natAbs) c.natAbs)

/-- The binary digits of the shorter number after its first. -/
def shorter (a b : Int) : Nat := Nat.log2 (min a.natAbs b.natAbs)

/-- What an operation does. No result means that the program stops with an error. -/
def Op.run (o : Op) (args : List Val) (s : State) : Option (Val × State) :=
  match o, args with
  | .add, [.int a, .int b] => some (.int (a + b), s.pay (longest a b (a + b)))
  | .sub, [.int a, .int b] => some (.int (a - b), s.pay (longest a b (a - b)))
  | .eq, [.int a, .int b] => some (.bool (a = b), s.pay (shorter a b))
  | .lt, [.int a, .int b] => some (.bool (a < b), s.pay (shorter a b))
  | .makeVector, [.int n, v] =>
    if 0 ≤ n then some (s.new (List.replicate n.toNat v)) else none
  | .vector, vs => some (s.new vs)
  | .vectorRef, [.vec id, .int i] => do
    let cells ← s.heap[id]?
    if 0 ≤ i then some (← cells[i.toNat]?, s) else none
  | .vectorSet, [.vec id, .int i, v] => do
    let cells ← s.heap[id]?
    if 0 ≤ i ∧ i.toNat < cells.length then
      some (.bool false, ⟨s.heap.set id (cells.set i.toNat v), s.steps⟩)
    else none
  | .vectorLength, [.vec id] => do some (.int (← s.heap[id]?).length, s)
  | .toNumber, [.vec id] => do
    let bs ← bools (← s.heap[id]?)
    some (.int (ofBits bs), s.pay bs.length)
  | .toVector, [.int n] =>
    if 0 ≤ n then some (s.new ((toBits n.toNat).map .bool)) else none
  | _, _ => none

/-- Evaluate from left to right. -/
def evalAll (ev : Expr → State → Option (Val × State)) :
    List Expr → State → Option (List Val × State)
  | [], s => some ([], s)
  | e :: es, s => do
    let (v, s) ← ev e s
    let (vs, s) ← evalAll ev es s
    some (v :: vs, s)

/-- Using the value of an expression, in an operation, a call or the test of an `if`, costs one
step. A constant is free, and a variable already pays when it is read. -/
def Expr.use : Expr → Nat
  | .int _ | .bool _ | .var _ => 0
  | _ => 1

/-- Evaluate `e` and use its value. -/
def used (ev : Expr → State → Option (Val × State)) (e : Expr) (s : State) : Option (Val × State) := do
  let (v, s) ← ev e s
  some (v, s.pay e.use)

/-- What an expression does. Reading a variable costs one step, and so do an `if` and an
operation, which adds what `Op.run` says. `fuel` limits how deep the evaluation goes. -/
def eval (p : Program) : Nat → List Val → Expr → State → Option (Val × State)
  | 0, _, _, _ => none
  | fuel + 1, env, e, s =>
    match e with
    | .int n => some (.int n, s)
    | .bool b => some (.bool b, s)
    | .var x => do some (← env[x]?, s.pay 1)
    | .op o args => do
      let (vs, s) ← evalAll (used (eval p fuel env)) args (s.pay 1)
      o.run vs s
    | .call f args => do
      let (vs, s) ← evalAll (used (eval p fuel env)) args s
      let g ← p[f]?
      if vs.length = g.params.length then eval p fuel vs g.body s else none
    | .ite c t e => do
      let (v, s) ← used (eval p fuel env) c (s.pay 1)
      if v = .bool false then eval p fuel env e s else eval p fuel env t s
    | .ifThen c t => do
      let (v, s) ← used (eval p fuel env) c (s.pay 1)
      if v = .bool false then some (.bool false, s) else eval p fuel env t s
    | .bind _ e body => do
      let (v, s) ← eval p fuel env e s
      eval p fuel (env ++ [v]) body s
    | .begin es => do
      let (vs, s) ← evalAll (eval p fuel env) es s
      some (← vs.getLast?, s)

end BetterBound
