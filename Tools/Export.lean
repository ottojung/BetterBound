import Lean

/-!
# The text form of a compiled submission

The Compile job, which runs code from the submission, compiles it and writes its
declarations in this format. The Check job, the trusted checker, reads that text and
never loads a compiled file from the submission. This closes the gap where a
crafted `.olean` could mislead Lean's loader, which trusts the layout of the
files it maps into memory.

The format is one JSON object:

    { "format": "betterbound-export-1",
      "imports": [ "BetterBound.Problems.ContainsOne", ... ],
      "names":  [ ... ], "levels": [ ... ], "exprs": [ ... ],
      "constants": [ ... ] }

`names`, `levels` and `exprs` are tables. Every entry is a short array whose first
element says what it is, and refers to earlier entries by their position, so a
term shared many times is written once and the reader rejects any forward or
out-of-range reference. Name 0 is the anonymous name and is not written.

* names: `["s", parent, "str"]` or `["n", parent, k]`
* levels: `["0"]`, `["s", l]`, `["m", l, l']`, `["i", l, l']`, `["p", name]`
* exprs: `["v", k]`, `["S", level]`, `["c", name, [levels]]`, `["a", f, x]`,
  `["l", name, binderInfo, type, body]`, `["f", name, binderInfo, type, body]`,
  `["z", name, type, value, body, nondep]`, `["N", "digits"]`, `["T", "text"]`,
  `["p", structName, k, e]`

Metadata (`mdata`) is not written: the kernel ignores it. Free variables and
metavariables cannot be written at all, as no checked declaration has them.

The reader is plain Lean code over parsed JSON, so malformed or hostile input can
only make it reject the file.
-/

open Lean

namespace BetterBound.Export

def formatTag : String := "betterbound-export-1"

/-! ## Writing -/

structure WState where
  names : Std.HashMap Name Nat := {}
  nameRows : Array Json := #[]
  levels : Std.HashMap Level Nat := {}
  levelRows : Array Json := #[]
  exprs : Std.HashMap Expr Nat := {}
  exprRows : Array Json := #[]

abbrev W := StateT WState (Except String)

partial def wName (n : Name) : W Nat := do
  if n.isAnonymous then return 0
  if let some i := (← get).names[n]? then return i
  let row ← match n with
    | .str p s => do let p ← wName p; pure (Json.arr #["s", p, s])
    | .num p k => do let p ← wName p; pure (Json.arr #["n", p, k])
    | .anonymous => unreachable!
  modifyGet fun s =>
    let i := s.nameRows.size + 1
    (i, { s with names := s.names.insert n i, nameRows := s.nameRows.push row })

partial def wLevel (l : Level) : W Nat := do
  if let some i := (← get).levels[l]? then return i
  let row ← match l with
    | .zero => pure (Json.arr #["0"])
    | .succ a => do pure (Json.arr #["s", ← wLevel a])
    | .max a b => do let a ← wLevel a; let b ← wLevel b; pure (Json.arr #["m", a, b])
    | .imax a b => do let a ← wLevel a; let b ← wLevel b; pure (Json.arr #["i", a, b])
    | .param n => do pure (Json.arr #["p", ← wName n])
    | .mvar _ => throw "a level metavariable cannot be exported"
  modifyGet fun s =>
    let i := s.levelRows.size
    (i, { s with levels := s.levels.insert l i, levelRows := s.levelRows.push row })

def binderCode : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def wExpr (e : Expr) : W Nat := do
  if let .mdata _ e' := e then return ← wExpr e'
  if let some i := (← get).exprs[e]? then return i
  let row ← match e with
    | .bvar k => pure (Json.arr #["v", k])
    | .sort l => do pure (Json.arr #["S", ← wLevel l])
    | .const n us => do
      let n ← wName n
      let us ← us.toArray.mapM wLevel
      pure (Json.arr #["c", n, Json.arr (us.map toJson)])
    | .app f a => do let f ← wExpr f; let a ← wExpr a; pure (Json.arr #["a", f, a])
    | .lam n t b bi => do
      let n ← wName n; let t ← wExpr t; let b ← wExpr b
      pure (Json.arr #["l", n, binderCode bi, t, b])
    | .forallE n t b bi => do
      let n ← wName n; let t ← wExpr t; let b ← wExpr b
      pure (Json.arr #["f", n, binderCode bi, t, b])
    | .letE n t v b nd => do
      let n ← wName n; let t ← wExpr t; let v ← wExpr v; let b ← wExpr b
      pure (Json.arr #["z", n, t, v, b, nd])
    | .lit (.natVal k) => pure (Json.arr #["N", toString k])
    | .lit (.strVal s) => pure (Json.arr #["T", s])
    | .proj s k x => do let s ← wName s; let x ← wExpr x; pure (Json.arr #["p", s, k, x])
    | .fvar _ => throw "a free variable cannot be exported"
    | .mvar _ => throw "a metavariable cannot be exported"
    | .mdata _ _ => unreachable!
  modifyGet fun s =>
    let i := s.exprRows.size
    (i, { s with exprs := s.exprs.insert e i, exprRows := s.exprRows.push row })

def wNames (ns : List Name) : W Json := do
  return Json.arr ((← ns.toArray.mapM wName).map toJson)

def wConstant (ci : ConstantInfo) : W Json := do
  let base : List (String × Json) := [
    ("name", toJson (← wName ci.name)),
    ("levelParams", ← wNames ci.levelParams),
    ("type", toJson (← wExpr ci.type))]
  let rest : List (String × Json) ← match ci with
    | .axiomInfo v => pure [("kind", "axiom"), ("unsafe", toJson v.isUnsafe)]
    | .defnInfo v => do
      let hints : Json := match v.hints with
        | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => toJson h.toNat
      let safety : String := match v.safety with
        | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
      pure [("kind", "def"), ("value", toJson (← wExpr v.value)), ("hints", hints),
        ("safety", toJson safety), ("all", ← wNames v.all)]
    | .thmInfo v => do
      pure [("kind", "thm"), ("value", toJson (← wExpr v.value)), ("all", ← wNames v.all)]
    | .opaqueInfo v => do
      pure [("kind", "opaque"), ("value", toJson (← wExpr v.value)),
        ("unsafe", toJson v.isUnsafe), ("all", ← wNames v.all)]
    | .quotInfo _ => throw "a submission may not declare the quotient type"
    | .inductInfo v => do
      pure [("kind", "induct"), ("numParams", toJson v.numParams),
        ("numIndices", toJson v.numIndices), ("all", ← wNames v.all),
        ("ctors", ← wNames v.ctors), ("numNested", toJson v.numNested),
        ("isRec", toJson v.isRec), ("unsafe", toJson v.isUnsafe),
        ("isReflexive", toJson v.isReflexive)]
    | .ctorInfo v => do
      pure [("kind", "ctor"), ("induct", toJson (← wName v.induct)), ("cidx", toJson v.cidx),
        ("numParams", toJson v.numParams), ("numFields", toJson v.numFields),
        ("unsafe", toJson v.isUnsafe)]
    | .recInfo v => do
      let rules ← v.rules.toArray.mapM fun r => do
        pure (Json.arr #[toJson (← wName r.ctor), toJson r.nfields, toJson (← wExpr r.rhs)])
      pure [("kind", "rec"), ("all", ← wNames v.all), ("numParams", toJson v.numParams),
        ("numIndices", toJson v.numIndices), ("numMotives", toJson v.numMotives),
        ("numMinors", toJson v.numMinors), ("rules", Json.arr rules), ("k", toJson v.k),
        ("unsafe", toJson v.isUnsafe)]
  return Json.mkObj (base ++ rest)

/-- The text form of a module's imports and declarations. -/
def toText (imports : Array Name) (constants : Array ConstantInfo) : Except String Json := do
  let (cs, s) ← (constants.mapM wConstant).run {}
  return Json.mkObj [
    ("format", formatTag),
    ("imports", Json.arr (imports.map (toJson ·.toString))),
    ("names", Json.arr s.nameRows), ("levels", Json.arr s.levelRows),
    ("exprs", Json.arr s.exprRows), ("constants", Json.arr cs)]

/-! ## Reading -/

/-- The largest de Bruijn index the reader accepts. Lean itself stores loose
bound variable ranges in a fixed number of bits. -/
def maxBVar : Nat := 2 ^ 16

/-- The largest numeral, in decimal digits, the reader accepts. -/
def maxDigits : Nat := 100000

structure Tables where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[]
  exprs : Array Expr := #[]

abbrev R := Except String

def getArr (j : Json) (what : String) : R (Array Json) :=
  match j with
  | .arr a => pure a
  | _ => throw s!"{what} must be an array"

def getNat (j : Json) (what : String) : R Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"{what} must be a natural number"

def getStr (j : Json) (what : String) : R String :=
  match j.getStr? with
  | .ok s => pure s
  | .error _ => throw s!"{what} must be a string"

def getBool (j : Json) (what : String) : R Bool :=
  match j with
  | .bool b => pure b
  | _ => throw s!"{what} must be true or false"

def ref {α : Type} (tbl : Array α) (j : Json) (what : String) : R α := do
  let i ← getNat j what
  match tbl[i]? with
  | some x => pure x
  | none => throw s!"{what} refers to entry {i}, which is not an earlier entry"

def readNames (rows : Array Json) : R (Array Name) := do
  let mut out : Array Name := #[.anonymous]
  for row in rows do
    let r ← getArr row "a name entry"
    let n ← match r with
      | #["s", p, s] => do pure (Name.str (← ref out p "a name") (← getStr s "a name part"))
      | #["n", p, k] => do pure (Name.num (← ref out p "a name") (← getNat k "a name part"))
      | _ => throw "malformed name entry"
    out := out.push n
  return out

def readLevels (names : Array Name) (rows : Array Json) : R (Array Level) := do
  let mut out : Array Level := #[]
  for row in rows do
    let r ← getArr row "a level entry"
    let l ← match r with
      | #["0"] => pure Level.zero
      | #["s", a] => do pure (Level.succ (← ref out a "a level"))
      | #["m", a, b] => do pure (Level.max (← ref out a "a level") (← ref out b "a level"))
      | #["i", a, b] => do pure (Level.imax (← ref out a "a level") (← ref out b "a level"))
      | #["p", n] => do pure (Level.param (← ref names n "a level parameter"))
      | _ => throw "malformed level entry"
    out := out.push l
  return out

def readBinder (j : Json) : R BinderInfo := do
  match ← getNat j "a binder kind" with
  | 0 => pure .default | 1 => pure .implicit | 2 => pure .strictImplicit
  | 3 => pure .instImplicit | _ => throw "unknown binder kind"

def readExprs (names : Array Name) (levels : Array Level) (rows : Array Json) :
    R (Array Expr) := do
  let mut out : Array Expr := #[]
  for row in rows do
    let r ← getArr row "an expression entry"
    let ex (j : Json) : R Expr := ref out j "an expression"
    let nm (j : Json) : R Name := ref names j "a name"
    let e ← match r with
      | #["v", k] => do
        let k ← getNat k "a bound variable"
        if k > maxBVar then throw "bound variable index too large"
        pure (Expr.bvar k)
      | #["S", l] => do pure (Expr.sort (← ref levels l "a level"))
      | #["c", n, us] => do
        let us ← (← getArr us "universe levels").mapM (ref levels · "a level")
        pure (Expr.const (← nm n) us.toList)
      | #["a", f, a] => do pure (Expr.app (← ex f) (← ex a))
      | #["l", n, bi, t, b] => do
        pure (Expr.lam (← nm n) (← ex t) (← ex b) (← readBinder bi))
      | #["f", n, bi, t, b] => do
        pure (Expr.forallE (← nm n) (← ex t) (← ex b) (← readBinder bi))
      | #["z", n, t, v, b, nd] => do
        pure (Expr.letE (← nm n) (← ex t) (← ex v) (← ex b) (← getBool nd "nondep"))
      | #["N", d] => do
        let d ← getStr d "a numeral"
        if d.length > maxDigits then throw "numeral too long"
        let some k := d.toNat? | throw "a numeral must be written in decimal digits"
        pure (Expr.lit (.natVal k))
      | #["T", s] => do pure (Expr.lit (.strVal (← getStr s "a string literal")))
      | #["p", s, k, x] => do pure (Expr.proj (← nm s) (← getNat k "a field index") (← ex x))
      | _ => throw "malformed expression entry"
    out := out.push e
  return out

def field (o : Json) (k : String) : R Json :=
  match o.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"a constant has no field {k}"

def readConstant (t : Tables) (o : Json) : R ConstantInfo := do
  let nm (k : String) : R Name := do ref t.names (← field o k) k
  let nms (k : String) : R (List Name) := do
    return (← (← getArr (← field o k) k).mapM (ref t.names · k)).toList
  let ex (k : String) : R Expr := do ref t.exprs (← field o k) k
  let nat (k : String) : R Nat := do getNat (← field o k) k
  let bool (k : String) : R Bool := do getBool (← field o k) k
  let cv : ConstantVal :=
    { name := (← nm "name"), levelParams := (← nms "levelParams"), type := (← ex "type") }
  match ← getStr (← field o "kind") "kind" with
  | "axiom" => return .axiomInfo { cv with isUnsafe := (← bool "unsafe") }
  | "def" =>
    let hints ← match ← field o "hints" with
      | .str "opaque" => pure ReducibilityHints.opaque
      | .str "abbrev" => pure .abbrev
      | j => do
        let h ← getNat j "hints"
        if h ≥ 2 ^ 32 then throw "hints too large"
        pure (.regular h.toUInt32)
    let safety ← match ← getStr (← field o "safety") "safety" with
      | "safe" => pure DefinitionSafety.safe | "unsafe" => pure .unsafe
      | "partial" => pure .partial | _ => throw "unknown safety"
    return .defnInfo { cv with value := (← ex "value"), hints := hints, safety := safety, all := (← nms "all") }
  | "thm" => return .thmInfo { cv with value := (← ex "value"), all := (← nms "all") }
  | "opaque" =>
    let value ← ex "value"
    let isUnsafe ← bool "unsafe"
    let all ← nms "all"
    return .opaqueInfo { cv with value, isUnsafe, all }
  | "induct" =>
    let numParams ← nat "numParams"
    let numIndices ← nat "numIndices"
    let all ← nms "all"
    let ctors ← nms "ctors"
    let numNested ← nat "numNested"
    let isRec ← bool "isRec"
    let isUnsafe ← bool "unsafe"
    let isReflexive ← bool "isReflexive"
    let v : InductiveVal :=
      { cv with numParams, numIndices, all, ctors, numNested, isRec, isUnsafe, isReflexive }
    return .inductInfo v
  | "ctor" =>
    let induct ← nm "induct"
    let cidx ← nat "cidx"
    let numParams ← nat "numParams"
    let numFields ← nat "numFields"
    let isUnsafe ← bool "unsafe"
    return .ctorInfo { cv with induct, cidx, numParams, numFields, isUnsafe }
  | "rec" =>
    let rules ← (← getArr (← field o "rules") "rules").mapM fun r => do
      match ← getArr r "a recursor rule" with
      | #[c, k, rhs] =>
        let ctor ← ref t.names c "a rule"
        let nfields ← getNat k "a rule"
        let rhs ← ref t.exprs rhs "a rule"
        pure ({ ctor, nfields, rhs } : RecursorRule)
      | _ => throw "malformed recursor rule"
    let all ← nms "all"
    let numParams ← nat "numParams"
    let numIndices ← nat "numIndices"
    let numMotives ← nat "numMotives"
    let numMinors ← nat "numMinors"
    let k ← bool "k"
    let isUnsafe ← bool "unsafe"
    let v : RecursorVal :=
      { cv with all, numParams, numIndices, numMotives, numMinors, rules := rules.toList, k, isUnsafe }
    return .recInfo v
  | k => throw s!"unknown kind of constant: {k}"

/-- A submission as the checker sees it. -/
structure Submission where
  imports : Array Name
  constants : Std.HashMap Name ConstantInfo

/-- Every name an inductive type refers to must be in the submission with the
right kind, so that the replay never looks up something missing. -/
def checkShapes (cs : Std.HashMap Name ConstantInfo) : R Unit := do
  for (n, ci) in cs.toList do
    if let .inductInfo v := ci then
      for m in v.all do
        unless cs[m]? matches some (.inductInfo _) do
          throw s!"{n} lists {m} in its mutual block, but {m} is not an inductive type here"
      for c in v.ctors do
        unless cs[c]? matches some (.ctorInfo _) do
          throw s!"{n} lists the constructor {c}, which is not a constructor here"

/-- A module name as the library's own files have them: parts of letters, digits and `_`.
Lean makes a file's path out of the parts as they are, so a part such as `..` or one with
a slash in it would load a file from anywhere on the machine. -/
def plainModule : Name → Bool
  | .str p s => (p.isAnonymous || plainModule p) && !s.isEmpty &&
      s.all fun c => c.isAlphanum || c == '_'
  | _ => false

/-- Read a submission from its text form. -/
def read (j : Json) : R Submission := do
  match j.getObjValAs? String "format" with
  | .ok f => unless f == formatTag do throw s!"unknown format {f}"
  | .error _ => throw "not a Better Bound export"
  let imports ← (← getArr (← field j "imports") "imports").mapM fun i => do
    let s ← getStr i "an import"
    let n := s.toName
    unless plainModule n do throw s!"bad import {s}"
    pure n
  let names ← readNames (← getArr (← field j "names") "names")
  let levels ← readLevels names (← getArr (← field j "levels") "levels")
  let exprs ← readExprs names levels (← getArr (← field j "exprs") "exprs")
  let t : Tables := { names, levels, exprs }
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for o in ← getArr (← field j "constants") "constants" do
    let ci ← readConstant t o
    if cs.contains ci.name then throw s!"{ci.name} is declared twice"
    cs := cs.insert ci.name ci
  checkShapes cs
  return { imports, constants := cs }

/-- The largest export file the checker reads, in bytes. -/
def maxBytes : Nat := 512 * 1024 * 1024

/-- The deepest nesting of arrays and objects the format uses is 5; anything
much deeper is refused before parsing, so the parser cannot run out of stack. -/
def maxDepth : Nat := 16

/-- How deeply arrays and objects nest in JSON text, ignoring brackets inside
strings. -/
def nestingDepth (b : ByteArray) : Nat := Id.run do
  let mut depth := 0
  let mut deepest := 0
  let mut inStr := false
  let mut esc := false
  for c in b do
    if inStr then
      if esc then esc := false
      else if c == 92 then esc := true
      else if c == 34 then inStr := false
    else if c == 34 then inStr := true
    else if c == 91 || c == 123 then
      depth := depth + 1
      if depth > deepest then deepest := depth
    else if c == 93 || c == 125 then depth := depth - 1
  return deepest

/-- Read a submission from a file. Any problem with the file is a rejection,
never a crash. -/
def readFile (path : System.FilePath) : IO (Except String Submission) := do
  let bytes ← try IO.FS.readBinFile path
    catch e => return .error s!"could not read the export: {e}"
  if bytes.size > maxBytes then return .error "the export is too large"
  if nestingDepth bytes > maxDepth then return .error "the export is nested too deeply"
  let some text := String.fromUTF8? bytes | return .error "the export is not valid UTF-8"
  match Json.parse text with
  | .error e => return .error s!"the export is not valid JSON: {e}"
  | .ok j => return read j

end BetterBound.Export
