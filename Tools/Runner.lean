import BetterBound.EveryInput
import BetterBound.Reader

/-!
# Reading and running programs

`eval` (`BetterBound.Language`) says what a program does, and every proof is about it. The tools
run programs with `run`. It gives the same answers and the same steps, but it keeps vectors in
arrays and it stops at a limit. Calls are free, so a program can go on for ever without
taking a step, and the limit counts steps and calls together. `bb-steps` compares the two.
Nothing here is trusted.
-/

namespace BetterBound.Runner

/-- The program in a file's text, which may have at most `most` words. The words of a program
take up less than ten tokens each, so a text with more is not read any further. -/
def readProgram (bytes : ByteArray) (most : Nat) : Except String Program := do
  let some text := String.fromUTF8? bytes | throw "the program is not plain text (UTF-8)"
  if (Reader.tokens text).length > 10 * most then
    throw s!"the program is far longer than the {most} words that a program may have"
  let p ← (Reader.read text).mapError ("the program cannot be read: " ++ ·)
  if p.size > most then
    throw s!"the program has {p.size} words, and it may have at most {most}"
  return p

/-- Why a run has no answer. -/
inductive Stop where
  | error
  | tooLong

structure State where
  heap : Array (Array Val)
  steps : Nat := 0
  calls : Nat := 0

abbrev Result := Except Stop (Val × State)

def State.new (s : State) (cells : Array Val) : Result :=
  .ok (.vec s.heap.size, { s with heap := s.heap.push cells, steps := s.steps + cells.size })

def op (limit : Nat) (o : Op) (args : List Val) (s : State) : Result :=
  match o, args with
  | .makeVector, [.int n, v] =>
    if n < 0 then .error .error
    else if n.toNat > limit then .error .tooLong
    else s.new (.replicate n.toNat v)
  | .vector, vs => s.new vs.toArray
  | .vectorRef, [.vec id, .int i] =>
    match s.heap[id]? with
    | some cells => if i < 0 then .error .error else
      match cells[i.toNat]? with
      | some v => .ok (v, s)
      | none => .error .error
    | none => .error .error
  | .vectorSet, [.vec id, .int i, v] =>
    let length := (s.heap.getD id #[]).size
    if 0 ≤ i ∧ i.toNat < length then
      .ok (.bool false, { s with heap := s.heap.modify id (·.setIfInBounds i.toNat v) })
    else .error .error
  | .vectorLength, [.vec id] =>
    match s.heap[id]? with
    | some cells => .ok (.int cells.size, s)
    | none => .error .error
  | .toNumber, [.vec id] =>
    let cells := s.heap.getD id #[]
    if cells.all (· matches .bool _) then
      let n := cells.foldr (fun v n => 2 * n + (if v = .bool true then 1 else 0)) 0
      .ok (.int n, { s with steps := s.steps + cells.size })
    else .error .error
  | .toVector, [.int n] =>
    if n < 0 then .error .error else
    let n := n.toNat
    s.new ((Array.range (if n = 0 then 0 else n.log2 + 1)).map fun i => .bool (n.testBit i))
  | _, _ =>
    -- arithmetic, which does not look at the vectors
    match o.run args ⟨[], s.steps⟩ with
    | some (v, t) => .ok (v, { s with steps := t.steps })
    | none => .error .error

mutual
/-- `eval`, within limits. The last step of a procedure is a jump, so a loop takes no space. -/
partial def eval (limit : Nat) (p : Array Proc) (env : Array Val) (e : Expr) (s : State) : Result :=
  if s.steps + s.calls > limit then .error .tooLong else
  match e with
  | .int n => .ok (.int n, s)
  | .bool b => .ok (.bool b, s)
  | .var x => match env[x]? with
    | some v => .ok (v, { s with steps := s.steps + 1 })
    | none => .error .error
  | .op o args => match evalAll limit p env args #[] { s with steps := s.steps + 1 } with
    | .ok (vs, s) => op limit o vs.toList s
    | .error e => .error e
  | .call f args => match evalAll limit p env args #[] s with
    | .ok (vs, s) => match p[f]? with
      | some g =>
        if vs.size = g.params.length then eval limit p vs g.body { s with calls := s.calls + 1 }
        else .error .error
      | none => .error .error
    | .error e => .error e
  | .ite c t e => match use limit p env c { s with steps := s.steps + 1 } with
    | .ok (v, s) => if v = .bool false then eval limit p env e s else eval limit p env t s
    | .error e => .error e
  | .ifThen c t => match use limit p env c { s with steps := s.steps + 1 } with
    | .ok (v, s) => if v = .bool false then .ok (v, s) else eval limit p env t s
    | .error e => .error e
  | .bind _ e body => match eval limit p env e s with
    | .ok (v, s) => eval limit p (env.push v) body s
    | .error e => .error e
  | .begin [] => .error .error
  | .begin [e] => eval limit p env e s
  | .begin (e :: es) => match eval limit p env e s with
    | .ok (_, s) => eval limit p env (.begin es) s
    | .error e => .error e
/-- `used`. -/
partial def use (limit : Nat) (p : Array Proc) (env : Array Val) (e : Expr) (s : State) : Result :=
  match eval limit p env e s with
  | .ok (v, s) => .ok (v, { s with steps := s.steps + e.use })
  | .error e => .error e
partial def evalAll (limit : Nat) (p : Array Proc) (env : Array Val) (es : List Expr)
    (done : Array Val) (s : State) : Except Stop (Array Val × State) :=
  match es with
  | [] => .ok (done, s)
  | e :: es => match use limit p env e s with
    | .ok (v, s) => evalAll limit p env es (done.push v) s
    | .error e => .error e
end

/-- Call the program. -/
def run (limit : Nat) (p : Program) (args : List Data) : Result :=
  let (vs, heap) := putAll args []
  match p.getLast? with
  | none => .error .error
  | some g =>
    if vs.length ≠ g.params.length then .error .error else
    match eval limit p.toArray vs.toArray g.body { heap := (heap.map List.toArray).toArray } with
    | .ok (v, s) => if s.steps + s.calls > limit then .error .tooLong else .ok (v, s)
    | .error e => .error e

/-- A value written out. None if it has more than `room` parts, as one that holds itself does. -/
partial def State.data (s : State) (v : Val) (room : Nat := 100000) : Option Data :=
  (go v).run' room
where
  go (v : Val) : StateT Nat Option Data := do
    let left ← get
    if left = 0 then failure
    set (left - 1)
    match v with
    | .int n => return .int n
    | .bool b => return .bool b
    | .vec id => return .vec (← (s.heap.getD id #[]).toList.mapM go)

/-- The inputs that a person types: expressions with spaces between them. -/
def readInputs (limit : Nat) (text : String) : Except String (List Data) := do
  let (es, rest) ← Reader.parse (Reader.tokens text)
  unless rest.isEmpty do throw "there is a ')' too many"
  es.mapM fun e => do
    match eval limit #[] #[] (← Reader.expr [] [] e) { heap := #[] } with
    | .ok (v, s) => match s.data v with
      | some d => return d
      | none => throw s!"{e.flat} is too large"
    | .error _ => throw s!"{e.flat} has no value"

end BetterBound.Runner
