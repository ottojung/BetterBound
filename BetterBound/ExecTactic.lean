import Lean
import BetterBound.Exec
import BetterBound.Encoding

/-!
# The tactic that follows a program, and the command that translates it

`scheme_stmts reference` translates the program `reference` and names the parts,
so that a proof can speak about them:

* `reference.stmt.f`, for each inner procedure `f`, is the statement it
  translates to, with the procedures before it left as names;
* `reference.stmt` is the statement of the whole program;
* `reference.main_eq : reference.main = reference.stmt`, checked by the kernel.

`wp` works on a goal `WP c Q R ⟨regs, heap, st⟩`. It follows `c` form by form
with the rules of `BetterBound.Exec`, and keeps the lists of registers and
vectors and the count of steps written out. It stops at

* a procedure that calls itself, where the proof uses a lemma about that loop, or
  `wp_loop` to unfold one round;
* the end of the statement, where the goal is the ending `Q` or `R`;
* a side condition it cannot prove, such as a position being inside a vector.
  `wp_side` tries first; what is left becomes a goal of its own, after the main
  ones.

At an `if` it makes one goal for each branch, with the outcome of the test as a
hypothesis, and drops a branch that `omega` shows cannot happen.
-/

namespace BetterBound.Exec

open Lean Meta Elab Tactic Command
open BetterBound BetterBound.Lang

/-! ## Translating a program -/

deriving instance ToExpr for Op
deriving instance ToExpr for Cond
deriving instance ToExpr for Stmt

/-- A statement as an expression, where the statements of earlier procedures are
written as their names. -/
partial def quoteStmt (named : List (Stmt × Name)) (s : Stmt) : Expr :=
  match named.find? (·.1 == s) with
  | some (_, n) => mkConst n
  | none => match s with
    | .seq a b => mkApp2 (mkConst ``Stmt.seq) (quoteStmt named a) (quoteStmt named b)
    | .ite c a b => mkApp3 (mkConst ``Stmt.ite) (toExpr c) (quoteStmt named a) (quoteStmt named b)
    | .fix a => mkApp (mkConst ``Stmt.fix) (quoteStmt named a)
    | s => toExpr s

unsafe def evalProgramImpl (e : Expr) : MetaM Scheme.Program :=
  evalExpr Scheme.Program (mkConst ``Scheme.Program) e

@[implemented_by evalProgramImpl]
opaque evalProgram (e : Expr) : MetaM Scheme.Program

/-- `scheme_stmts p` names the statements the program `p` translates to. -/
elab "scheme_stmts " id:ident : command => liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo id
  let prog ← evalProgram (mkConst p)
  let addDef (n : Name) (v : Expr) : TermElabM Unit := do
    addAndCompile <| .defnDecl
      { name := n, levelParams := [], type := mkConst ``Stmt, value := v
        hints := .abbrev, safety := .safe }
  let mut named : List (Stmt × Name) := []
  for (f, c) in prog.fns.zip prog.env do
    let n := p ++ `stmt ++ Name.mkSimple f.name
    addDef n (quoteStmt named c.2)
    named := (c.2, n) :: named
  let n := p ++ `stmt
  addDef n (quoteStmt named prog.main)
  let main := mkApp (mkConst ``Scheme.Program.main) (mkConst p)
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Stmt) main (mkConst n)
  let dec := mkApp2 (mkConst ``instDecidableEqStmt) main (mkConst n)
  let pf := mkApp3 (mkConst ``of_decide_eq_true) ty dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  addDecl <| .thmDecl { name := p ++ `main_eq, levelParams := [], type := ty, value := pf }

/-! ## Expressions -/

/-- The elements of a list expression, computing the list if it is not written
out. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    match e.getAppFnArgs with
    | (``List.nil, _) => return acc
    | (``List.cons, #[_, a, t]) => go t (acc.push a)
    | _ =>
      let e' ← whnfD e
      match e'.getAppFnArgs with
      | (``List.nil, _) => return acc
      | (``List.cons, #[_, a, t]) => go t (acc.push a)
      | _ => throwError "wp: the list {e} is not written out"
  go (← instantiateMVars e) #[]

def valTy : Expr := mkConst ``Val
def natTy : Expr := mkConst ``Nat
def cellsTy : Expr := mkApp (mkConst ``List [0]) (mkConst ``Bool)

def mkVals (xs : Array Expr) : Expr :=
  xs.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) valTy a t) (mkApp (mkConst ``List.nil [0]) valTy)

def mkHeap (xs : Array Expr) : Expr :=
  xs.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) cellsTy a t)
    (mkApp (mkConst ``List.nil [0]) cellsTy)

/-- A literal number. -/
def natLit? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | (``Nat.zero, _) => some 0
  | _ => match e with
    | .lit (.natVal n) => some n
    | _ => none

/-- `e` as `x + n` with a literal `n`. -/
def splitAdd (e : Expr) : Option Expr × Nat :=
  match natLit? e with
  | some n => (none, n)
  | none => match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      match natLit? b with
      | some n => (some a, n)
      | none => (some e, 0)
    | _ => (some e, 0)

def mkAddLit (x : Option Expr) (n : Nat) : Expr :=
  match x with
  | none => mkNatLit n
  | some x => if n = 0 then x else mkNatAdd x (mkNatLit n)

/-- `e + n`, keeping one literal at the end. -/
def addLit (e : Expr) (n : Nat) : Expr :=
  let (x, k) := splitAdd e
  mkAddLit x (k + n)

/-- The value a register holds. -/
inductive V where
  | nat (k : Expr)
  | int (z : Expr)
  | vec (id : Nat)

def V.isInt : V → Bool
  | .int _ => true
  | _ => false

/-- Read a value. -/
def readVal (r : Nat) (e : Expr) : MetaM V := do
  let e ← instantiateMVars e
  let rec go (e : Expr) (fuel : Nat) : MetaM V := do
    match e.getAppFnArgs with
    | (``N, #[k]) => return .nat k
    | (``Val.num, #[z]) =>
      match z.getAppFnArgs with
      | (``Nat.cast, #[_, _, k]) => return .nat k
      | (``Int.ofNat, #[k]) => return .nat k
      | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return .nat (mkNatLit n)
      | _ => return .int z
    | (``Val.vec, #[i]) =>
      match natLit? (← instantiateMVars i) with
      | some i => return .vec i
      | none => throwError "wp: register {r} holds a vector that is not written out: {e}"
    | _ =>
      match fuel with
      | 0 => throwError "wp: the value of register {r} is not known: {e}"
      | fuel + 1 =>
        let e' ← whnfR e
        if e' == e then throwError "wp: the value of register {r} is not known: {e}"
        go e' fuel
  go e 3

def mkN (k : Expr) : Expr := mkApp (mkConst ``N) k
def mkVecVal (i : Nat) : Expr := mkApp (mkConst ``Val.vec) (mkNatLit i)
def mkNumVal (z : Expr) : Expr := mkApp (mkConst ``Val.num) z

/-- `rfl` for `a = b`, checked by the kernel. -/
def rflOf (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a
def rflNat (a : Expr) : Expr := rflOf natTy a
def someVal (v : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [0]) valTy v
def rflReg (v : Expr) : Expr := rflOf (mkApp (mkConst ``Option [0]) valTy) (someVal v)
def rflCells (cs : Expr) : Expr :=
  rflOf (mkApp (mkConst ``Option [0]) cellsTy) (mkApp2 (mkConst ``Option.some [0]) cellsTy cs)
def rflVals (l : Expr) : Expr := rflOf (mkApp (mkConst ``List [0]) valTy) l
def rflHeap (l : Expr) : Expr := rflOf (mkApp (mkConst ``List [0]) cellsTy) l
def rflBool (b : Expr) : Expr := rflOf (mkConst ``Bool) b

/-! ## One step -/

/-- Unfold a named statement until its head is a constructor. Gives back the
name if it is a procedure that calls itself. -/
partial def headStmt (c : Expr) : MetaM Expr := do
  let c ← instantiateMVars c
  match c.getAppFn with
  | .const n _ =>
    if (← getEnv).isConstructor n then return c
    match ← unfoldDefinition? c with
    | some c' =>
      let c'' ← headStmt c'.headBeta
      if c''.isAppOf ``Stmt.fix then return c else return c''
    | none => return c
  | _ => return c.headBeta

/-- The rule `n` with its arguments given by name. The kernel checks the result. -/
def rule (n : Name) (args : List (Name × Expr)) : MetaM Expr := do
  let info ← getConstInfo n
  let rec go (ty : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    match ty with
    | .forallE x _ b _ =>
      match args.lookup x with
      | some a => go b (acc.push a)
      | none => throwError "wp: {n} needs {x}"
    | _ => return acc
  return mkAppN (mkConst n) (← go info.type #[])

/-- What a step leaves: goals to go on with, and side conditions. -/
structure Left where
  main : List MVarId := []
  side : List MVarId := []

/-- Bring the goal to the form `WP c Q R ⟨regs, heap, st⟩` if it is an ending
that is itself a `WP`, moving `Tick`s into the steps. -/
partial def normGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty := ty.consumeMData.headBeta
  match ty.getAppFnArgs with
  | (``Tick, #[Q, e]) =>
    match e.getAppFnArgs with
    | (``Env.mk, #[regs, heap, st]) =>
      let g' ← g.replaceTargetDefEq
        (mkApp Q (mkApp3 (mkConst ``Env.mk) regs heap (addLit st 1))).headBeta
      normGoal g'
    | _ => return g
  | _ => g.replaceTargetDefEq ty

/-- Follow one form. `none` if there is nothing to follow. -/
def step (g : MVarId) : MetaM (Option Left) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let (``WP, #[c, Q, R, e]) := ty.getAppFnArgs | return none
  let e ← if e.isAppOf ``Env.mk then pure e else whnfD e
  let (``Env.mk, #[regsE, heapE, st]) := e.getAppFnArgs
    | throwError "wp: the state is not written out: {e}"
  let c ← headStmt c
  let regs ← listElems regsE
  let regsE := mkVals regs
  let heap ← listElems heapE
  let heapE := mkHeap heap
  let env (regs heap st : Expr) := mkApp3 (mkConst ``Env.mk) regs heap st
  let tag ← g.getTag
  let newGoal (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty tag
  let cont (Q : Expr) (regs heap st : Expr) := (mkApp Q (env regs heap st)).headBeta
  let reg (r : Nat) : MetaM Expr := do
    if h : r < regs.size then return regs[r]
    else throwError "wp: register {r} is not listed"
  let vecOf (r : Nat) : MetaM (Nat × Expr) := do
    match ← readVal r (← reg r) with
    | .vec i => if h : i < heap.size then return (i, heap[i]) else throwError "wp: no vector {i}"
    | _ => throwError "wp: register {r} does not hold a vector"
  let natOf (r : Nat) : MetaM Expr := do
    match ← readVal r (← reg r) with
    | .nat k => return k
    | .int z => throwError "wp: register {r} may be negative: {z}"
    | _ => throwError "wp: register {r} does not hold a number"
  let setR (d : Nat) (v : Expr) : Expr := mkVals (regs.modify d fun _ => v)
  let lit (e : Expr) : MetaM Nat := do
    match natLit? (← instantiateMVars e) with
    | some n => return n
    | none => match natLit? (← whnfD e) with
      | some n => return n
      | none => throwError "wp: not a literal register: {e}"
  let done (pf : Expr) (g' : Expr) (side : List Expr := []) : MetaM (Option Left) := do
    g.assign pf
    return some { main := [← normGoal g'.mvarId!], side := side.map (·.mvarId!) }
  -- the arguments every rule starts with
  let ctx (regs' heap' st' g' : Expr) (hst : Option Expr := none) : List (Name × Expr) :=
    [(`Q, Q), (`R, R), (`regs, regsE), (`heap, heapE), (`st, st), (`regs', regs'),
      (`heap', heap'), (`st', st'), (`hr, rflVals regs'), (`hh, rflHeap heap'),
      (`hst, hst.getD (rflNat st')), (`h, g')]
  match c.getAppFnArgs with
  | (``Stmt.skip, _) =>
    let g' ← newGoal (cont Q regsE heapE st)
    done (← rule ``WP.skip (ctx regsE heapE st g')) g'
  | (``Stmt.again, _) =>
    let st' := addLit st 1
    let g' ← newGoal (cont R regsE heapE st')
    done (← rule ``WP.again (ctx regsE heapE st' g')) g'
  | (``Stmt.seq, #[a, b]) =>
    let Q' := mkApp3 (mkConst ``WP) b Q R
    let g' ← newGoal (mkApp4 (mkConst ``WP) a Q' R (env regsE heapE st))
    done (← rule ``WP.seq ((`a, a) :: (`b, b) :: ctx regsE heapE st g')) g'
  | (``Stmt.ite, #[cond, a, b]) =>
    let (isEq, x, y) ← match cond.getAppFnArgs with
      | (``Cond.eq, #[x, y]) => pure (true, x, y)
      | (``Cond.ne, #[x, y]) => pure (false, x, y)
      | _ => throwError "wp: not a condition: {cond}"
    let (x, y) := (← lit x, ← lit y)
    let (vx, vy) := (← readVal x (← reg x), ← readVal y (← reg y))
    let st' := addLit st 1
    let toInt : V → MetaM Expr
      | .nat k => return mkApp3 (Lean.mkConst ``Nat.cast [0]) (Lean.mkConst ``Int) (Lean.mkConst ``instNatCastInt) k
      | .int z => return z
      | .vec _ => throwError "wp: a test compares a vector"
    let int := vx.isInt || vy.isInt
    let (tyE, m, n) ← if int then pure (mkConst ``Int, ← toInt vx, ← toInt vy)
      else match vx, vy with
        | .nat m, .nat n => pure (natTy, m, n)
        | _, _ => throwError "wp: a test compares a vector"
    let val (e : Expr) := if int then mkNumVal e else mkN e
    let eqP := mkApp3 (mkConst ``Eq [1]) tyE m n
    let neP := mkApp3 (mkConst ``Ne [1]) tyE m n
    let tick (Q : Expr) := mkApp (mkConst ``Tick) Q
    -- the branch that pays the jump past the other one is written first
    let (p₁, Q₁, p₂, Q₂) := if isEq then (eqP, Q, neP, tick Q) else (neP, tick Q, eqP, Q)
    let goalFor (c Q' : Expr) := mkApp4 (mkConst ``WP) c Q' R (env regsE heapE st')
    let mkBranch (p c Q' : Expr) : MetaM (Expr × Option MVarId) := do
      -- a test of two literals has one outcome
      if !int then
        if let (some m', some n') := (natLit? m, natLit? n) then
          let holds := (m' == n') == p.isAppOf ``Eq
          if holds then
            let g' ← newGoal (goalFor c Q')
            return (.lam `h p g' .default, some g'.mvarId!)
          else
            let no ← if p.isAppOf ``Eq then do
                pure <| mkApp4 (mkConst ``absurd [0]) p (goalFor c Q') (.bvar 0)
                  (← mkDecideProof (mkNot p))
              else pure <| mkApp4 (mkConst ``absurd [0]) eqP (goalFor c Q') (rflNat m) (.bvar 0)
            return (.lam `h p no .default, none)
      let g' ← newGoal (.forallE `h p (goalFor c Q') .default)
      return (g', some g'.mvarId!)
    let (e₁, g₁) ← mkBranch p₁ a Q₁
    let (e₂, g₂) ← mkBranch p₂ b Q₂
    let name := match isEq, int with
      | true, false => ``WP.ite_eq
      | false, false => ``WP.ite_ne
      | true, true => ``WP.ite_eq_int
      | false, true => ``WP.ite_ne_int
    g.assign (← rule name ([(`a, a), (`b, b), (`x, mkNatLit x), (`y, mkNatLit y), (`m, m), (`n, n),
      (`hx, rflReg (val m)), (`hy, rflReg (val n)), (`ht, e₁), (`he, e₂)] ++ ctx regsE heapE st' e₁))
    return some { main := (g₁.toList ++ g₂.toList) }
  | (``Stmt.op, #[o]) =>
    match o.getAppFnArgs with
    | (``Op.const, #[d, n]) =>
      let d ← lit d
      let regs' := setR d (mkN n)
      let st' := addLit st 1
      let g' ← newGoal (cont Q regs' heapE st')
      done (← rule ``WP.const ([(`d, mkNatLit d), (`n, n)] ++ ctx regs' heapE st' g')) g'
    | (``Op.copy, #[d, r]) =>
      let (d, r) := (← lit d, ← lit r)
      let v ← reg r
      let regs' := setR d v
      let st' := addLit st 1
      let g' ← newGoal (cont Q regs' heapE st')
      done (← rule ``WP.copy ([(`d, mkNatLit d), (`r, mkNatLit r), (`v, v), (`h0, rflReg v)] ++ ctx regs' heapE st' g')) g'
    | (``Op.inc, #[r]) =>
      let r ← lit r
      let st' := addLit st 1
      match ← readVal r (← reg r) with
      | .nat k =>
        let k' := addLit k 1
        let regs' := setR r (mkN k')
        let g' ← newGoal (cont Q regs' heapE st')
        done (← rule ``WP.inc ([(`r, mkNatLit r), (`k, k), (`k', k'), (`h0, rflReg (mkN k)), (`hk, rflNat k')] ++
          ctx regs' heapE st' g')) g'
      | .int z =>
        let z' ← mkAppM ``HAdd.hAdd #[z, toExpr (1 : Int)]
        let regs' := setR r (mkNumVal z')
        let g' ← newGoal (cont Q regs' heapE st')
        done (← rule ``WP.inc_int ([(`r, mkNatLit r), (`k, z), (`h0, rflReg (mkNumVal z))] ++
          ctx regs' heapE st' g')) g'
      | .vec _ => throwError "wp: adding to a vector"
    | (``Op.dec, #[r]) =>
      let r ← lit r
      let st' := addLit st 1
      match ← readVal r (← reg r) with
      | .nat k =>
        let (x, n) := splitAdd k
        if n = 0 then
          let side ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[mkNatLit 0, k])
          let k' ← mkAppM ``HSub.hSub #[k, mkNatLit 1]
          let regs' := setR r (mkN k')
          let g' ← newGoal (cont Q regs' heapE st')
          done (← rule ``WP.dec_pos ([(`r, mkNatLit r), (`k, k), (`h0, rflReg (mkN k)), (`hk, side)] ++
            ctx regs' heapE st' g')) g' [side]
        else
          let k' := mkAddLit x (n - 1)
          let regs' := setR r (mkN k')
          let g' ← newGoal (cont Q regs' heapE st')
          done (← rule ``WP.dec ([(`r, mkNatLit r), (`k, k), (`k', k'), (`h0, rflReg (mkN k)), (`hk, rflNat k)] ++
            ctx regs' heapE st' g')) g'
      | .int z =>
        let z' ← mkAppM ``HSub.hSub #[z, toExpr (1 : Int)]
        let regs' := setR r (mkNumVal z')
        let g' ← newGoal (cont Q regs' heapE st')
        done (← rule ``WP.dec_int ([(`r, mkNatLit r), (`k, z), (`h0, rflReg (mkNumVal z))] ++
          ctx regs' heapE st' g')) g'
      | .vec _ => throwError "wp: subtracting from a vector"
    | (``Op.mkvec, #[d, l]) =>
      let (d, l) := (← lit d, ← lit l)
      let k ← natOf l
      let cells := mkApp3 (mkConst ``List.replicate [0]) (mkConst ``Bool) k (mkConst ``false)
      let heap' := mkHeap (heap.push cells)
      let regs' := setR d (mkVecVal heap.size)
      let st' ← match natLit? k with
        | some n => pure (addLit st (1 + 2 * n))
        | none => pure (addLit (mkNatAdd st (mkNatMul (mkNatLit 2) k)) 1)
      let hst ← mkStepsProof st (mkNatAdd (mkNatLit 1) (mkNatMul (mkNatLit 2) k)) st'
      let g' ← newGoal (cont Q regs' heap' st')
      done (← rule ``WP.mkvec ([(`d, mkNatLit d), (`l, mkNatLit l), (`k, k), (`id, mkNatLit heap.size),
        (`h0, rflReg (mkN k)), (`hid, rflNat (mkNatLit heap.size))] ++ ctx regs' heap' st' g' hst)) g'
    | (``Op.read, #[d, v, i]) =>
      let (d, v, i) := (← lit d, ← lit v, ← lit i)
      let (id, cs) ← vecOf v
      let k ← natOf i
      let regs' := setR d (mkN (mkApp2 (mkConst ``bit) cs k))
      let st' := addLit st 1
      let side ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[cs]])
      let g' ← newGoal (cont Q regs' heapE st')
      done (← rule ``WP.read ([(`d, mkNatLit d), (`v, mkNatLit v), (`i, mkNatLit i), (`id, mkNatLit id),
        (`k, k), (`cs, cs), (`h0, rflReg (mkVecVal id)), (`h1, rflCells cs), (`h2, rflReg (mkN k)),
        (`hk, side)] ++ ctx regs' heapE st' g')) g' [side]
    | (``Op.write, #[v, i, r]) =>
      let (v, i, r) := (← lit v, ← lit i, ← lit r)
      let (id, cs) ← vecOf v
      let k ← natOf i
      let x ← natOf r
      let st' := addLit st 1
      let side ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[cs]])
      let setTo (y : Expr) : Expr :=
        mkHeap (heap.modify id fun _ =>
          mkApp4 (mkConst ``List.set [0]) (mkConst ``Bool) cs k y)
      match x.getAppFnArgs with
      | (``bit, #[ds, j]) =>
        let y := mkApp4 (mkConst ``List.getD [0]) (mkConst ``Bool) ds j (mkConst ``false)
        let heap' := setTo y
        let g' ← newGoal (cont Q regsE heap' st')
        done (← rule ``WP.write_bit ([(`v, mkNatLit v), (`i, mkNatLit i), (`r, mkNatLit r), (`id, mkNatLit id),
          (`k, k), (`j, j), (`cs, cs), (`ds, ds), (`h0, rflReg (mkVecVal id)), (`h1, rflCells cs),
          (`h2, rflReg (mkN k)), (`h3, rflReg (mkN x)), (`hk, side)] ++ ctx regsE heap' st' g')) g' [side]
      | _ =>
        let dec ← mkAppM ``Decidable.decide #[← mkEq x (mkNatLit 1)]
        let (y, hx, sides) ← match natLit? x with
          | some 0 => pure (mkConst ``false, ← mkDecideProof (← mkAppM ``LE.le #[x, mkNatLit 1]), [])
          | some 1 => pure (mkConst ``true, ← mkDecideProof (← mkAppM ``LE.le #[x, mkNatLit 1]), [])
          | _ => do
            let hx ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[x, mkNatLit 1])
            pure (dec, hx, [hx])
        let heap' := setTo y
        let g' ← newGoal (cont Q regsE heap' st')
        done (← rule ``WP.write ([(`v, mkNatLit v), (`i, mkNatLit i), (`r, mkNatLit r), (`id, mkNatLit id),
          (`k, k), (`x, x), (`cs, cs), (`y, y), (`h0, rflReg (mkVecVal id)), (`h1, rflCells cs),
          (`h2, rflReg (mkN k)), (`h3, rflReg (mkN x)), (`hk, side), (`hx, hx), (`hy, rflBool y)] ++
          ctx regsE heap' st' g')) g' (side :: sides)
    | (``Op.len, #[d, v]) =>
      let (d, v) := (← lit d, ← lit v)
      let (id, cs) ← vecOf v
      let n ← mkAppM ``List.length #[cs]
      let regs' := setR d (mkN n)
      let st' := addLit st 1
      let g' ← newGoal (cont Q regs' heapE st')
      done (← rule ``WP.len ([(`d, mkNatLit d), (`v, mkNatLit v), (`id, mkNatLit id), (`n, n), (`cs, cs),
        (`h0, rflReg (mkVecVal id)), (`h1, rflCells cs), (`hn, rflNat n)] ++ ctx regs' heapE st' g')) g'
    | (``Op.toNum, #[d, v]) =>
      let (d, v) := (← lit d, ← lit v)
      let (id, cs) ← vecOf v
      let n ← mkAppM ``List.length #[cs]
      let regs' := setR d (mkN (mkApp (mkConst ``ofBits) cs))
      let st' := addLit (mkNatAdd st (mkNatMul (mkNatLit 2) n)) 1
      let hst ← mkStepsProof st (mkNatAdd (mkNatLit 1) (mkNatMul (mkNatLit 2) n)) st'
      let g' ← newGoal (cont Q regs' heapE st')
      done (← rule ``WP.toNum ([(`d, mkNatLit d), (`v, mkNatLit v), (`id, mkNatLit id), (`cs, cs),
        (`h0, rflReg (mkVecVal id)), (`h1, rflCells cs)] ++ ctx regs' heapE st' g' hst)) g'
    | (``Op.toBits, #[d, r]) =>
      let (d, r) := (← lit d, ← lit r)
      let k ← natOf r
      let cells := mkApp (mkConst ``BetterBound.toBits) k
      let n ← mkAppM ``List.length #[cells]
      let heap' := mkHeap (heap.push cells)
      let regs' := setR d (mkVecVal heap.size)
      let st' := addLit (mkNatAdd st (mkNatMul (mkNatLit 2) n)) 1
      let hst ← mkStepsProof st (mkNatAdd (mkNatLit 1) (mkNatMul (mkNatLit 2) n)) st'
      let g' ← newGoal (cont Q regs' heap' st')
      done (← rule ``WP.toBits ([(`d, mkNatLit d), (`r, mkNatLit r), (`k, k), (`id, mkNatLit heap.size),
        (`h0, rflReg (mkN k)), (`hid, rflNat (mkNatLit heap.size))] ++ ctx regs' heap' st' g' hst)) g'
    | _ => throwError "wp: not an operation: {o}"
  | _ => return none
where
  /-- `st + c = st'`, by `omega`. -/
  mkStepsProof (st c st' : Expr) : MetaM Expr := do
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkNatAdd st c) st')
    let gs ← Lean.Elab.Term.TermElabM.run' <| Tactic.run m.mvarId! do
      evalTactic (← `(tactic| omega))
    unless gs.isEmpty do throwError "wp: could not add up the steps"
    instantiateMVars m

/-! ## The tactics -/

/-- Proves the side conditions of `wp`: a position is inside a vector, a number
is above 0 or is a bit. Extend it with `macro_rules`. -/
syntax "wp_side" : tactic
macro_rules
  | `(tactic| wp_side) => `(tactic| first
    | assumption
    | omega
    | exact bit_le _ _
    | (simp only [List.length_set, List.length_replicate, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_singleton] at *; omega)
    | (split <;> omega))

/-- Follow the program until nothing more can be followed. -/
partial def follow (g : MVarId) : TacticM Left := do
  let g ← normGoal g
  -- a branch: name the outcome, and drop it if it cannot happen
  let ty ← instantiateMVars (← g.getType)
  if ty.isForall && ty.bindingBody!.isAppOf ``WP then
    let n ← g.withContext do
      let used := (← getLCtx).foldl (init := 0) fun k d =>
        if d.userName.toString.startsWith "h_" then k + 1 else k
      return Name.mkSimple s!"h_{used + 1}"
    let (_, g) ← g.intro n
    let dead ← try
        let gs ← Tactic.run g (do evalTactic (← `(tactic| (exfalso; omega))))
        pure gs.isEmpty
      catch _ => pure false
    if dead then return {}
    return ← follow g
  match ← step g with
  | none => return { main := [g] }
  | some l =>
    let mut out : Left := {}
    for s in l.side do
      let gs ← try Tactic.run s (do evalTactic (← `(tactic| wp_side))) catch _ => pure [s]
      out := { out with side := out.side ++ gs }
    for m in l.main do
      let l' ← follow m
      out := { main := out.main ++ l'.main, side := out.side ++ l'.side }
    return out

/-- Follow the program; see the module's documentation. -/
elab "wp" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let l ← follow g
  setGoals (l.main ++ l.side ++ rest)

/-- Unfold one round of the procedure the goal is about, and follow it. -/
macro "wp_loop" : tactic => `(tactic| (refine WP.loop ?_; wp))

/-- On a goal that says the program `p`, with its machine code, halts within some
number of steps with a correct answer: follow `p` from its start up to its first
loop. `p` needs `scheme_stmts p` first. -/
macro "wp_program " p:ident : tactic => do
  let eq := mkIdentFrom p (p.getId ++ `main_eq)
  `(tactic| (refine runs (p := $p) (n := (Scheme.Program.vars $p).length - 1) ?_; rw [$eq:ident]; wp))

/-- Proves that two states, or two values, are the same up to arithmetic. -/
syntax "env_eq" : tactic
macro_rules
  | `(tactic| env_eq) =>
    `(tactic| first | with_reducible rfl | assumption | omega | (congr 1 <;> env_eq))

/-- `wp_exact h` closes a goal that says the same as `h` up to arithmetic in the
values of the variables, such as `N (i + 1 + k)` for `N (i + (k + 1))`. Values left
as `_` in `h` are found from the goal. -/
macro "wp_exact " t:term : tactic =>
  `(tactic| (refine' cast ?wp_eq $t; case wp_eq => env_eq))

end BetterBound.Exec
