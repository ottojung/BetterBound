import BetterBound.Machines.Build
import BetterBound.Prices.Digits
import BetterBound.Reader
/-!
# Whole numbers as their binary digits

Programs that copy another machine keep that machine's numbers as `Prices/Digits.lean` does: a
number is a linked list of its binary digits, and a whole number is `(vector negative? digits)`.
This file states the results about them in terms of `Data`, and lets a program that starts with
the procedures of `Digits.digits` use them.
-/
namespace BetterBound

/-- A linked list: `(vector first rest)`, and `#f` for the empty list. -/
def Data.list : List Data → Data
  | [] => .bool false
  | d :: ds => .vec [d, Data.list ds]

/-- Binary digits, the lowest first. -/
def Data.digits (l : List Bool) : Data := Data.list (l.map .bool)

/-- A whole number: `(vector negative? digits)`. -/
def Data.whole (z : Int) : Data := .vec [.bool (z < 0), .digits (toBits z.natAbs)]

namespace Machines

/-! ## A longer program does the same -/

theorem eval_append (p q : Program) : ∀ n env e s r, eval p n env e s = some r →
    eval (p ++ q) n env e s = some r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [eval] at h
  | succ n ih =>
    intro env e s r h
    rw [eval.eq_def] at h ⊢
    simp only at h ⊢
    cases e with
    | int | bool | var => exact h
    | op o args =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, evalAll_mono (used_mono (ih env)) _ _ _ h1, h2⟩
    | call f args =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, g, h2, h3⟩ := h
      refine ⟨a, evalAll_mono (used_mono (ih env)) _ _ _ h1, g, keep h2 q, ?_⟩
      split at h3
      · next hl => rw [ite_eq_left hl]; exact ih _ _ _ _ h3
      · cases h3
    | ite c t e =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a, used_mono (ih env) _ _ _ h1, ?_⟩
      split at h2
      · next hl => rw [ite_eq_left hl]; exact ih _ _ _ _ h2
      · next hl => rw [ite_eq_right hl]; exact ih _ _ _ _ h2
    | ifThen c t =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a, used_mono (ih env) _ _ _ h1, ?_⟩
      split at h2
      · next hl => rw [ite_eq_left hl]; exact h2
      · next hl => rw [ite_eq_right hl]; exact ih _ _ _ _ h2
    | bind _ e b =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, ih _ _ _ _ h1, ih _ _ _ _ h2⟩
    | begin es =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, evalAll_mono (ih env) _ _ _ h1, h2⟩

theorem Does.append {p : Program} {f : Nat} {ds : List Data} {d : Data} {c : Nat}
    (h : Does p f ds d c) (q : Program) : Does (p ++ q) f ds d c := fun H vs t hs => by
  obtain ⟨g, h1, h2, n, v, s, h3, h4⟩ := h H vs t hs
  exact ⟨g, keep h1 q, h2, n, v, s, eval_append _ _ _ _ _ _ _ h3, h4⟩

/-! ## The operations of `Digits.digits` -/

theorem chain_iff {H : Heap} {l : List Bool} {v : Val} :
    Digits.Chain H v l ↔ Shows H v (.digits l) := by
  induction l generalizing v with
  | nil => simp [Digits.Chain, Data.digits, Data.list, Shows]
  | cons b l ih =>
    simp only [Digits.Chain, Data.digits, List.map_cons, Data.list, Shows, ShowsAll]
    constructor
    · rintro ⟨i, w, rfl, h1, h2⟩
      exact ⟨i, _, rfl, h1, _, _, rfl, rfl, _, _, rfl, ih.mp h2, rfl⟩
    · rintro ⟨i, _, rfl, h1, _, _, rfl, rfl, w, _, rfl, h2, rfl⟩
      exact ⟨i, w, rfl, h1, ih.mpr h2⟩

theorem whole_iff {H : Heap} {z : Int} {v : Val} : Digits.Whole H v z ↔ Shows H v (.whole z) := by
  simp only [Digits.Whole, Digits.Num, Data.whole, Shows, ShowsAll]
  constructor
  · rintro ⟨i, w, rfl, h1, h2⟩
    exact ⟨i, _, rfl, h1, _, _, rfl, rfl, _, _, rfl, chain_iff.mp h2, rfl⟩
  · rintro ⟨i, _, rfl, h1, _, _, rfl, rfl, w, _, rfl, h2, rfl⟩
    exact ⟨i, w, rfl, h1, chain_iff.mpr h2⟩

/-- Two values. -/
theorem showsAll_two {H : Heap} {vs : List Val} {a b : Data} (h : ShowsAll H vs [a, b]) :
    ∃ v w, vs = [v, w] ∧ Shows H v a ∧ Shows H w b := by
  simp only [ShowsAll] at h
  obtain ⟨v, _, rfl, h1, w, _, rfl, h2, rfl⟩ := h
  exact ⟨v, w, rfl, h1, h2⟩

theorem does_add (x y : Int) : Does Digits.digits 12 [.whole x, .whole y] (.whole (x + y))
    (160 * (1 + longest x y (x + y))) := fun H vs t hs => by
  obtain ⟨v, w, rfl, h1, h2⟩ := showsAll_two hs
  exact (Digits.add_spec (whole_iff.mpr h1) (whole_iff.mpr h2)).mono fun u s ⟨⟨H', h3⟩, h4, h5⟩ =>
    ⟨⟨H', h3.symm⟩, whole_iff.mp h4, h5⟩

theorem does_subtract (x y : Int) : Does Digits.digits 13 [.whole x, .whole y] (.whole (x - y))
    (160 * (1 + longest x y (x - y))) := fun H vs t hs => by
  obtain ⟨v, w, rfl, h1, h2⟩ := showsAll_two hs
  exact (Digits.subtract_spec (whole_iff.mpr h1) (whole_iff.mpr h2)).mono
    fun u s ⟨⟨H', h3⟩, h4, h5⟩ => ⟨⟨H', h3.symm⟩, whole_iff.mp h4, h5⟩

theorem does_less (x y : Int) : Does Digits.digits 15 [.whole x, .whole y] (.bool (x < y))
    (50 * (1 + shorter x y)) := fun H vs t hs => by
  obtain ⟨v, w, rfl, h1, h2⟩ := showsAll_two hs
  exact (Digits.less_spec (whole_iff.mpr h1) (whole_iff.mpr h2)).mono
    fun u s ⟨h3, h4, h5⟩ => ⟨h4 ▸ List.prefix_refl _, by simpa [Shows] using h3, h5⟩

/-! ## Constants -/

/-- An expression that makes a list of digits. -/
def digitsExpr : List Bool → Expr
  | [] => .bool false
  | b :: l => .op .vector [.bool b, digitsExpr l]

/-- An expression that makes a whole number. -/
def wholeExpr (z : Int) : Expr := .op .vector [.bool (z < 0), digitsExpr (toBits z.natAbs)]

section
variable {p : Program} {env : List Val} {H : Heap}

theorem makes_digits (l : List Bool) : Makes p env H (digitsExpr l) (.digits l) (4 * l.length) := by
  induction l with
  | nil => exact makes_bool
  | cons b l ih =>
    exact (makes_vector (makes_cons makes_bool (makes_cons ih makes_nil)) rfl).le
      (by simp only [List.length_cons, List.length_nil]; omega)

theorem makes_whole (z : Int) :
    Makes p env H (wholeExpr z) (.whole z) (4 * (toBits z.natAbs).length + 4) :=
  (makes_vector (makes_cons makes_bool (makes_cons (makes_digits _) makes_nil)) rfl).le
    (by simp only [List.length_cons, List.length_nil]; omega)

variable {g : List Info} {self : Nat} {names : List String}

theorem fine_vector {es : List Expr} (h : ∀ e ∈ es, Fine p g self names e) :
    Fine p g self names (.op .vector es) := fine_op h rfl (by simp)

theorem fine_digits (l : List Bool) : Fine p g self names (digitsExpr l) := by
  induction l with
  | nil => exact fine_bool
  | cons b l ih =>
    exact fine_vector (List.forall_mem_cons.mpr ⟨fine_bool, List.forall_mem_singleton.mpr ih⟩)

theorem fine_whole (z : Int) : Fine p g self names (wholeExpr z) :=
  fine_vector (List.forall_mem_cons.mpr ⟨fine_bool, List.forall_mem_singleton.mpr (fine_digits _)⟩)
end

/-! ## Reading more procedures -/

open Lean Elab Term in
/-- `procedures! "f g" "(define (h x) (f (g x)))"` reads procedures that come after the
procedures `f` and `g` of a program. -/
syntax (name := proceduresLit) "procedures!" str str : term
open Lean Elab Term in
@[term_elab proceduresLit] def elabProcedures : TermElab := fun stx _ => do
  let before := Reader.tokens (stx[1].isStrLit?.getD "")
  let read : Except String Program := do
    let (sxs, _) ← Reader.parse (Reader.tokens (stx[2].isStrLit?.getD ""))
    let mut p : Program := []
    for sx in sxs do
      let .list (.atom "define" :: .list (.atom f :: ps) :: body) := sx | throw "not a procedure"
      let params ← ps.mapM fun | .atom s => .ok s | e => .error s!"not a name: {e.flat}"
      let e ← (Reader.forms (before ++ p.map (·.name) ++ [f]) params body).mapError (s!"in {f}: " ++ ·)
      p := p ++ [⟨f, params, e⟩]
    return p
  match read with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[2] e

/-! ## The number of digits -/

theorem length_go (f n : Nat) (h : n ≤ f) : (toBits.go f n).length = if n = 0 then 0 else n.log2 + 1 := by
  induction f generalizing n with
  | zero => simp [toBits.go, show n = 0 by omega]
  | succ f ih =>
    simp only [toBits.go]
    split
    · next h0 => simp
    · next h0 =>
      rw [List.length_cons, ih _ (by omega), Nat.log2_def n]
      by_cases h2 : 2 ≤ n
      · rw [ite_eq_right (by omega), ite_eq_left h2]
      · rw [ite_eq_left (by omega), ite_eq_right h2]

theorem length_toBits (n : Nat) : (toBits n).length = if n = 0 then 0 else n.log2 + 1 :=
  length_go n n (Nat.le_refl _)

theorem length_toBits_le (n : Nat) : (toBits n).length ≤ n.log2 + 1 := by
  rw [length_toBits]; split <;> omega

end Machines
end BetterBound
