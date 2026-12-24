import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.ThreeSat.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `three-sat`

It tries all 4096 choices of the 12 unknowns, one after another. The choice is
a vector of 12 bits, `choice`, that starts as all 0 and is stepped like a binary
counter: unknown `v` is true when bit `v` is 1. For each choice it checks the
conditions in order and stops checking that choice at the first condition that
fails. For a statement, it works out the unknown's number from its 4 bits by
counting up (adding 1, 2, 4 and 8 for the bits that are 1), reads the choice's
bit there and compares it with the wanted value. If every condition holds, the
answer is 1. When the counter wraps round to all 0 again, every choice has
failed and the answer is 0. Its work grows in step with the number of
conditions, times 4096. This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `len`, its length; 2 `twelve`;
3 `one`; 4 `zero`; 5 `choice`, the counter (vector 1); 6 `pos`, the cell of the
row being read; 7 `sat`, whether the conditions checked so far hold (in `check`)
or whether some statement of this condition holds (inside a condition); 8 `idx`,
an unknown's number; 9 `bit`, a bit read; 10 `val`, the choice's bit for the
unknown; 11 `k`, the counter's cell being stepped; 12 `answer`.
-/

namespace BetterBound.Problems.ThreeSat

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts

Facts about lists, the numbers that lists of bits spell, and a way to run
straight-line code as a function. Nothing here is about this program. -/

/-- Keep casts outside, as `SortBytes/Swaps.lean` explains. -/
theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] pull_add_one

theorem drop_after {α : Type} {x L M : List α} {P : Nat} (h : x.drop P = L ++ M) :
    x.drop (P + L.length) = M := by
  rw [← List.drop_drop, h]; simp

theorem getElem?_of_drop {α : Type} {x L M : List α} {P j : Nat} (h : x.drop P = L ++ M)
    (hj : j < L.length) : x[P + j]? = L[j]? := by
  rw [← List.getElem?_drop, h, List.getElem?_append_left hj]

theorem length_of_drop {α : Type} {x L : List α} {P : Nat} (h : x.drop P = L)
    (hP : P ≤ x.length) : x.length = P + L.length := by
  rw [← h, List.length_drop]; omega

/-- A row of `K` equal bits, then `L`. -/
theorem ofBits_replicate_append (b : Bool) (L : List Bool) :
    ∀ K, ofBits (List.replicate K b ++ L) = (if b then 2 ^ K - 1 else 0) + 2 ^ K * ofBits L
  | 0 => by cases b <;> simp
  | K + 1 => by
    have ih := ofBits_replicate_append b L K
    have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    simp only [List.replicate_succ, List.cons_append, ofBits, ih, Nat.pow_succ]
    cases b <;> simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] <;> omega

theorem ofBits_lt : ∀ l : List Bool, ofBits l < 2 ^ l.length
  | [] => by simp [ofBits]
  | b :: bs => by
    have := ofBits_lt bs
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Two rows of bits of the same length that spell the same number are equal. -/
theorem ofBits_inj : ∀ (a b : List Bool), a.length = b.length → ofBits a = ofBits b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, e => by
    simp only [ofBits] at e
    have hxy : x = y := by cases x <;> cases y <;> simp at e ⊢ <;> omega
    subst hxy
    have : ofBits xs = ofBits ys := by cases x <;> simp at e <;> omega
    rw [ofBits_inj xs ys (by simpa using h) this]

theorem set_replicate_append (K : Nat) (r v : Bool) (R : List Bool) :
    (List.replicate K false ++ r :: R).set K v = List.replicate K false ++ v :: R := by
  rw [List.set_append_right _ _ (by simp)]; simp

/-- Running straight-line code (no `fix`, no `again`) as a function, as in
`Multiply/Reference.lean`: `none` for a fault or for code it does not run. -/
def ev : Stmt → State → Option State
  | .skip, s => some s
  | .op o, s => if (exec o.instr s).status = .running then some (exec o.instr s) else none
  | .seq a b, s => match ev a s with
    | some u => ev b u
    | none => none
  | .ite (.eq x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev t (tick s 1) else (ev e (tick s 1)).map (tick · 1)
    | _, _ => none
  | .ite (.ne x y) t e, s =>
    match s.regs x, s.regs y with
    | .num m, .num n => if m = n then ev e (tick s 1) else (ev t (tick s 1)).map (tick · 1)
    | _, _ => none
  | _, _ => none

theorem ev_sound : ∀ (c : Stmt) (s t : State), ev c s = some t → Big c s t
  | .skip, s, t, h => by simp [ev] at h; subst h; exact Big.skip _
  | .op o, s, t, h => by
    simp only [ev] at h
    split at h
    · cases h; exact Big.op _ _ (by assumption)
    · cases h
  | .seq a b, s, t, h => by
    simp only [ev] at h
    split at h
    · exact Big.seq (ev_sound a s _ (by assumption)) (ev_sound b _ t h)
    · cases h
  | .ite (.eq x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_eq_true hx hy (by assumption) (ev_sound c _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_eq_false hx hy (by assumption) (ev_sound e _ r hr)
    · cases h
  | .ite (.ne x y) c e, s, t, h => by
    simp only [ev] at h
    split at h
    · rename_i m n hx hy
      split at h
      · exact Big.ite_ne_false hx hy (by assumption) (ev_sound e _ t h)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Big.ite_ne_true hx hy (by assumption) (ev_sound c _ r hr)
    · cases h
  | .fix _, _, _, h => by simp [ev] at h
  | .again, _, _, h => by simp [ev] at h

/-- `k` additions of one to register `r`, as `(set! x (+ x k))` translates to. -/
theorem rep_inc (r : Reg) : ∀ (k n : Nat) (s : State), s.status = .running →
    s.regs r = .num (n : Int) →
    ∃ t, Big (Stmt.rep k (.op (.inc r))) s t ∧ t.status = .running ∧ t.heap = s.heap ∧
      t.steps = s.steps + k ∧ t.regs r = .num ((n + k : Nat) : Int) ∧
      ∀ r', r' ≠ r → t.regs r' = s.regs r'
  | 0, n, s, _, hr => ⟨s, Big.skip _, by assumption, rfl, rfl, by simpa using hr, fun _ _ => rfl⟩
  | k + 1, n, s, hs, hr => by
    have hu : Big (.op (.inc r)) s (exec (Op.inc r).instr s) :=
      Big.op _ _ (by simp [exec, hr, State.next, hs])
    obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := rep_inc r k (n + 1) (exec (Op.inc r).instr s)
      (by simp [exec, hr, State.next, hs]) (by simp [exec, hr, State.next, setReg])
    refine ⟨t, Big.rep_succ hu ht, h1, by simp [h2, exec, hr, State.next], ?_, ?_, ?_⟩
    · simp [h3, exec, hr, State.next]; omega
    · rw [h4]; congr 2; omega
    · intro r' hr'
      rw [h5 r' hr']; simp [exec, hr, State.next, setReg, hr']

/-- `(set! x (+ x k))` adds `k` to `x` in `k` steps and changes nothing else. -/
theorem bump_spec (r : Reg) (k n : Nat) (s : State) (hk : 1 ≤ k) (hs : s.status = .running)
    (hr : s.regs r = .num (n : Int)) :
    ∃ t, Big (Scheme.bump r k true) s t ∧ t.status = .running ∧ t.heap = s.heap ∧
      t.steps = s.steps + k ∧ t.regs r = .num ((n + k : Nat) : Int) ∧
      ∀ r', r' ≠ r → t.regs r' = s.regs r' := by
  unfold Scheme.bump
  by_cases h1 : k = 1
  · subst h1
    refine ⟨exec (Op.inc r).instr s, Big.op _ _ (by simp [exec, hr, State.next, hs]), ?_, ?_, ?_,
      ?_, ?_⟩
    all_goals simp_all [exec, State.next, setReg]
  · simp only [h1, ite_false]
    exact rep_inc r k n s hs hr

/-! ## The program -/

/-- The reference program. `literal` reads one statement and sets `sat` to 1 if
it holds for the choice; `check` goes through the conditions while they hold;
`bump` steps the counter; `search` checks one choice and moves to the next. -/
def reference : Scheme.Program := scheme! "
(define (three-sat row)
  (define len (vector-length row))
  (define twelve 12)
  (define one 1)
  (define zero 0)
  (define choice 0)
  (define pos 0)
  (define sat 0)
  (define idx 0)
  (define bit 0)
  (define val 0)
  (define k 0)
  (define answer 0)
  (define (literal)
    (set! idx 0)
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 1)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 2)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 4)))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= bit one) (set! idx (+ idx 8)))
    (set! val (vector-ref choice idx))
    (set! bit (vector-ref row pos))
    (set! pos (+ pos 1))
    (if (= val bit) (set! sat 1)))
  (define (check)
    (if (not (= pos len))
        (begin
          (set! sat 0)
          (literal)
          (literal)
          (literal)
          (if (= sat one) (check)))))
  (define (bump)
    (if (not (= k twelve))
        (begin
          (set! bit (vector-ref choice k))
          (if (= bit one)
              (begin
                (vector-set! choice k zero)
                (set! k (+ k 1))
                (bump))
              (vector-set! choice k one)))))
  (define (search)
    (set! pos 0)
    (set! sat 1)
    (check)
    (if (= sat one)
        (set! answer 1)
        (begin
          (set! k 0)
          (bump)
          (if (not (= k twelve)) (search)))))
  (set! choice (make-vector twelve 0))
  (search)
  answer)"

/-! ## What it translates to -/

/-- Reading one bit of an unknown's number, worth `k`: `bit`, `pos`, `idx`. -/
def bitStmts (k : Nat) : List Stmt :=
  [.op (.read 9 0 6), .op (.inc 6), .ite (.eq 9 3) (Scheme.bump 8 k true) .skip]

/-- The end of `literal`: read the choice's bit and the wanted value. -/
def lastStmts : List Stmt :=
  [.op (.read 10 5 8), .op (.read 9 0 6), .op (.inc 6), .ite (.eq 10 9) (.op (.const 7 1)) .skip]

/-- `literal`. -/
def literal : Stmt :=
  Stmt.block ([.op (.const 8 0)] ++ bitStmts 1 ++ bitStmts 2 ++ bitStmts 4 ++ bitStmts 8 ++
    lastStmts)

/-- `check`. -/
def checkBody : Stmt :=
  .ite (.ne 6 1) (Stmt.block [.op (.const 7 0), literal, literal, literal,
    .ite (.eq 7 3) .again .skip]) .skip

/-- `bump`. -/
def bumpBody : Stmt :=
  .ite (.ne 11 2) (Stmt.block [.op (.read 9 5 11),
    .ite (.eq 9 3) (Stmt.block [.op (.write 5 11 4), .op (.inc 11), .again])
      (.op (.write 5 11 3))]) .skip

/-- The end of `search`: answer 1, or step the counter and go on unless it
wrapped. -/
def decideChoice : Stmt :=
  .ite (.eq 7 3) (.op (.const 12 1))
    (Stmt.block [.op (.const 11 0), .fix bumpBody, .ite (.ne 11 2) .again .skip])

/-- `search`. -/
def searchBody : Stmt :=
  Stmt.block [.op (.const 6 0), .op (.const 7 1), .fix checkBody, decideChoice]

/-- The program's twelve definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 12), .op (.const 3 1), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0)]

theorem reference_main : reference.main =
    .seq (Stmt.block (defs ++ [.op (.mkvec 5 2), .fix searchBody])) (.op (.copy 0 12)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

end BetterBound.Problems.ThreeSat
