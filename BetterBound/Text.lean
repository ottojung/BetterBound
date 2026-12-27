import BetterBound.Data
import BetterBound.Scheme
/-!
# Programs and values as text

A program is printed as R5RS Scheme. `vector->number` and `number->vector` are not R5RS, so
`prelude` defines them, and prelude and program together run in an ordinary R5RS Scheme.
Nothing is proved about the printing. `scheme!` (`BetterBound.Reader`) reads the text back.
-/
namespace BetterBound

/-- Text in brackets. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Inhabited, BEq

partial def SExp.flat : SExp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map SExp.flat) ++ ")"

/-- Printed from column `col` on, on one line if it fits. -/
partial def SExp.pretty (col : Nat) (e : SExp) : String :=
  let line := e.flat
  if col + line.length ≤ 80 then line else
  let new (n : Nat) := "\n" ++ "".pushn ' ' (min n 60)
  let rest (n : Nat) (xs : List SExp) := String.join (xs.map fun x => new n ++ x.pretty n)
  match e with
  | .atom s => s
  | .list (.atom "if" :: c :: branches) => "(if " ++ c.pretty (col + 4) ++ rest (col + 4) branches ++ ")"
  | .list (.atom "let*" :: .list bs :: body) =>
    let binds := bs.map fun
      | .list [.atom x, e] => "(" ++ x ++ " " ++ e.pretty (col + 9 + x.length) ++ ")"
      | b => b.flat
    "(let* (" ++ (new (col + 7)).intercalate binds ++ ")" ++ rest (col + 2) body ++ ")"
  | .list (.atom "define" :: head :: body) => "(define " ++ head.flat ++ rest (col + 2) body ++ ")"
  | .list (.atom "begin" :: es) => "(begin" ++ rest (col + 2) es ++ ")"
  | .list (.atom f :: e :: es) =>
    "(" ++ f ++ " " ++ e.pretty (col + f.length + 2) ++ rest (col + f.length + 2) es ++ ")"
  | .list xs => "(" ++ (new (col + 1)).intercalate (xs.map (·.pretty (col + 1))) ++ ")"

mutual
partial def Expr.sexp (procs names : List String) : Expr → SExp
  | .int n => .atom (toString n)
  | .bool b => .atom (if b then "#t" else "#f")
  | .var x => .atom (names.getD x "?")
  | .op o es => .list (.atom o.name :: es.map (·.sexp procs names))
  | .call f es => .list (.atom (procs.getD f "?") :: es.map (·.sexp procs names))
  | .ite c t e => .list [.atom "if", c.sexp procs names, t.sexp procs names, e.sexp procs names]
  | .ifThen c t => .list [.atom "if", c.sexp procs names, t.sexp procs names]
  | .bind x e b => binds [.list [.atom x, e.sexp procs names]] (names ++ [x]) b
  | .begin es => .list (.atom "begin" :: es.map (·.sexp procs names))
where
  /-- One `let*` for names given one after another. -/
  binds (done : List SExp) (names : List String) : Expr → SExp
    | .bind x e b => binds (done ++ [.list [.atom x, e.sexp procs names]]) (names ++ [x]) b
    | b => .list (.atom "let*" :: .list done :: b.forms procs names)
/-- The forms of a body. -/
partial def Expr.forms (procs names : List String) : Expr → List SExp
  | .begin es => es.map (·.sexp procs names)
  | e => [e.sexp procs names]
end

/-- The program as R5RS text. -/
def Program.text (p : Program) : String :=
  let procs := p.map (·.name)
  "\n\n".intercalate (p.map fun f => (SExp.list (.atom "define" ::
    .list ((f.name :: f.params).map .atom) :: f.body.forms procs f.params)).pretty 0) ++ "\n"

/-! ## Values -/

/-- A value as an expression that makes it: `(vector 1 #t)`. -/
partial def Data.text : Data → String
  | .int n => toString n
  | .bool b => if b then "#t" else "#f"
  | .vec ds => "(" ++ " ".intercalate ("vector" :: ds.map Data.text) ++ ")"

/-- A value as R5RS's `write` prints it: `#(1 #t)`. -/
partial def Data.written : Data → String
  | .int n => toString n
  | .bool b => if b then "#t" else "#f"
  | .vec ds => "#(" ++ " ".intercalate (ds.map Data.written) ++ ")"

/-- The value `v` in a heap, written out. None if it goes more than `depth` vectors deep, as
a vector that holds itself does. -/
def Data.of (h : Heap) : Nat → Val → Option Data
  | _, .int n => some (.int n)
  | _, .bool b => some (.bool b)
  | 0, .vec _ => none
  | depth + 1, .vec id => do return .vec (← (← h[id]?).mapM (Data.of h depth))

/-! ## A file for an ordinary Scheme -/

/-- The two conversions in plain R5RS. -/
def prelude : String := "(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))
"

/-- The program as a file that an ordinary R5RS Scheme runs: `title` as comments, a call on an
example with its answer if that is known, the prelude, and the program in the words of `text`. -/
def Program.file (p : Program) (title : List String) (sample : List Data) (answer : Option Data)
    (text : String) : String :=
  let name := (p.getLast?.map (·.name)).getD "?"
  String.join (title.map ("; " ++ · ++ "\n")) ++
  ";\n" ++
  "; This file runs in any R5RS Scheme. vector->number and number->vector are not part of\n" ++
  "; R5RS, so they are defined first. " ++
  (match answer with
    | some d => s!"For example, this prints {d.written}"
    | none => "This prints the answer to one input") ++ ":\n" ++
  ";   (write (" ++ " ".intercalate (name :: sample.map Data.text) ++ "))\n\n" ++
  prelude ++ "\n" ++ text

end BetterBound
