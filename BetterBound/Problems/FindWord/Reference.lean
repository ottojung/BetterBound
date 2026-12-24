import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.FindWord.Task

/-!
# The reference program for `find-word`

It tries every start position in the text, from the first on. At each position
it compares all 16 bits of the word with the 16 bits of the text there, and does
not stop early inside the window: a flag `same` starts at 1 and turns 0 at any
difference. If the whole window matched, the answer is 1. If fewer than 16 bits
of text are left, the answer is 0. This file uses only Lean's core library.

The input row holds the word in cells 0 to 15 and the text from cell 16 on. The
proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `row`, the input; 1 `len`, its length; 2 `pos`, the
cell where the window starts; 3 `i`, the position in the word; 4 `j`, the cell
of the row compared with it (`pos + i`); 5 `same`, the flag; 6 `a` and 7 `b`,
the two bits read; 8 `sixteen`; 9 `one`; 10 `found`, the answer.
-/

namespace BetterBound.Problems.FindWord

open BetterBound BetterBound.Lang BetterBound.Scheme

set_option linter.unusedSimpArgs false

/-! ## General facts about lists and numbers -/

theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega

attribute [-simp] Int.natCast_add
attribute [local simp] pull_add_one

/-- A word of 16 bits appears in a text exactly when, at some position `p` with
16 bits of text from it, every bit of the word is the text's bit there. -/
theorem appears_iff (word text : List Bool) (hw : word.length = 16) :
    Appears word text ↔
      ∃ p, p + 16 ≤ text.length ∧ ∀ k, k < 16 → word[k]? = text[p + k]? := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.length, by simp [hw], fun k hk => ?_⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · rintro ⟨p, hp, hk⟩
    have hword : (text.drop p).take 16 = word := by
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take]
      split
      · rw [List.getElem?_drop, hk k (by omega)]
      · rw [List.getElem?_eq_none (by omega)]
    refine ⟨text.take p, (text.drop p).drop 16, ?_⟩
    rw [← hword, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-! ## The program -/

/-- The reference program: try every window of 16 bits, and compare all 16 bits
of each. `window` compares one bit and calls itself while bits are left in the
word and in the row; `search` tries one position and calls itself on the next if
that window was whole and did not match. -/
def reference : Scheme.Program := scheme! "
(define (find-word row)
  (define len (vector-length row))
  (define pos 16)
  (define i 0)
  (define j 0)
  (define same 0)
  (define a 0)
  (define b 0)
  (define sixteen 16)
  (define one 1)
  (define found 0)
  (define (window)
    (if (not (= i sixteen))
        (if (not (= j len))
            (begin
              (set! a (vector-ref row i))
              (set! b (vector-ref row j))
              (if (not (= a b))
                  (set! same 0))
              (set! i (+ i 1))
              (set! j (+ j 1))
              (window)))))
  (define (search)
    (set! i 0)
    (set! j pos)
    (set! same 1)
    (window)
    (if (= i sixteen)
        (if (= same one)
            (set! found 1)
            (begin
              (set! pos (+ pos 1))
              (search)))))
  (search)
  found)"

/-! ## What it translates to -/

/-- One round of `window`, before it calls itself: compare bit `i` of the word
with cell `j` of the row, and move both on. -/
def compareBit : List Stmt := [.op (.read 6 0 3), .op (.read 7 0 4),
  .ite (.ne 6 7) (.op (.const 5 0)) .skip, .op (.inc 3), .op (.inc 4)]

/-- `window`. -/
def windowBody : Stmt :=
  .ite (.ne 3 8) (.ite (.ne 4 1) (Stmt.block (compareBit ++ [.again])) .skip) .skip

/-- The start of `search`: a new window at `pos`. -/
def startWindow : List Stmt := [.op (.const 3 0), .op (.copy 4 2), .op (.const 5 1),
  .fix windowBody]

/-- The end of `search`: answer 1, try the next position, or stop. -/
def decideWindow : Stmt :=
  .ite (.eq 3 8) (.ite (.eq 5 9) (.op (.const 10 1)) (.seq (.op (.inc 2)) .again)) .skip

/-- `search`. -/
def searchBody : Stmt := Stmt.block (startWindow ++ [decideWindow])

/-- The program's ten definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 16), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 16), .op (.const 9 1),
  .op (.const 10 0)]

theorem reference_main : reference.main =
    .seq (Stmt.block (defs ++ [.fix searchBody])) (.op (.copy 0 10)) := by decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## Its proof -/

/-- `agree x P n`: the first `n` cells of `x` are the `n` cells from `P` on. -/
def agree (x : List Bool) (P : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => agree x P k && (x[k]? == x[P + k]?)

theorem agree_iff (x : List Bool) (P : Nat) :
    ∀ n, agree x P n = true ↔ ∀ k, k < n → x[k]? = x[P + k]? := by
  intro n
  induction n with
  | zero => simp [agree]
  | succ n ih =>
    simp only [agree, Bool.and_eq_true, ih, beq_iff_eq]
    constructor
    · rintro ⟨h, h'⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h k hk
      · exact h'
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

theorem flag_succ (x : List Bool) (P I : Nat) :
    (if x[I]? = x[P + I]? then (if agree x P I = true then 1 else 0) else 0 : Nat) =
      (if agree x P (I + 1) = true then 1 else 0) := by
  by_cases h1 : x[I]? = x[P + I]? <;> by_cases h2 : agree x P I = true <;>
    simp [agree, h1, h2]

/-- The input is found: some window of 16 cells from cell 16 on matches the
word in cells 0 to 15. -/
def Found (x : List Bool) : Prop := ∃ Q, 16 ≤ Q ∧ Q + 16 ≤ x.length ∧ agree x Q 16 = true

theorem found_iff (word text : List Bool) (hw : word.length = 16) :
    Found (word ++ text) ↔ Appears word text := by
  have key : ∀ p k, k < 16 →
      ((word ++ text)[k]? = (word ++ text)[16 + p + k]? ↔ word[k]? = text[p + k]?) := by
    intro p k hk
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hw]
    have : 16 + p + k - 16 = p + k := by omega
    rw [this]
  rw [appears_iff word text hw]
  constructor
  · rintro ⟨Q, hQ, hQl, hag⟩
    refine ⟨Q - 16, by simp [hw] at hQl; omega, fun k hk => ?_⟩
    have h := (agree_iff _ _ 16).mp hag k hk
    have hQ' : Q = 16 + (Q - 16) := by omega
    rw [hQ'] at h
    exact (key _ k hk).mp h
  · rintro ⟨p, hp, hk⟩
    refine ⟨16 + p, by omega, by simp [hw]; omega, (agree_iff _ _ 16).mpr fun k hkk => ?_⟩
    exact (key p k hkk).mpr (hk k hkk)

/-- What the program keeps in its registers: the window starts at `P`, the word
position is `I`, the row cell is `J` and the flag is `S`. -/
structure Is (x : List Bool) (P I J S : Nat) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [x]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num (x.length : Int)
  r2 : s.regs 2 = .num (P : Int)
  r3 : s.regs 3 = .num (I : Int)
  r4 : s.regs 4 = .num (J : Int)
  r5 : s.regs 5 = .num (S : Int)
  r8 : s.regs 8 = .num 16
  r9 : s.regs 9 = .num 1
  r10 : s.regs 10 = .num 0

theorem Is.tick {x : List Bool} {P I J S : Nat} {s : State} (h : Is x P I J S s) (k : Nat) :
    Is x P I J S (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Solve `Big c s ?t` for straight-line `c` (as `big_auto` in `SortBytes`). -/
macro "find_word_big" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp_all [Op.instr, exec, State.next, State.cells?, setReg])
  | apply Big.block_cons
  | apply Big.seq))

/-- The two steps that move `i` and `j` on. -/
theorem move_on {x : List Bool} {P I S : Nat} {s : State} (h : Is x P I (P + I) S s) :
    ∃ t, Big (Stmt.block [.op (.inc 3), .op (.inc 4)]) s t ∧
      Is x P (I + 1) (P + (I + 1)) S t ∧ t.steps = s.steps + 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => find_word_big
  case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> omega
  all_goals simp_all [exec, State.next, State.cells?, setReg] <;> omega

/-- One round of `window`: compare bit `I` of the word with cell `P + I`. The
flag keeps its value if they are the same and turns 0 if not. -/
theorem compare_bit {x : List Bool} {P I S : Nat} {s : State} (h : Is x P I (P + I) S s)
    (hJ : P + I < x.length) :
    ∃ t, Big (Stmt.block compareBit) s t ∧
      Is x P (I + 1) (P + (I + 1)) (if x[I]? = x[P + I]? then S else 0) t ∧
      t.steps ≤ s.steps + 7 := by
  have hI : I < x.length := by omega
  obtain ⟨u, hu, hu1, hu6, hu7, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.read 6 0 3), .op (.read 7 0 4)]) s u ∧ Is x P I (P + I) S u ∧
      u.regs 6 = .num (if x[I] then 1 else 0) ∧ u.regs 7 = .num (if x[P + I] then 1 else 0) ∧
      u.steps = s.steps + 2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    refine ⟨?t, ?big, ?is, ?r6, ?r7, ?st⟩
    case big => find_word_big
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  have hx1 : x[I]? = some x[I] := List.getElem?_eq_getElem hI
  have hx2 : x[P + I]? = some x[P + I] := List.getElem?_eq_getElem hJ
  by_cases hb : x[I] = x[P + I]
  · have hite : Big (.ite (.ne 6 7) (.op (.const 5 0)) .skip) u (Lang.tick u 1) :=
      Big.ite_ne_false hu6 hu7 (by rw [hb]) (Big.skip _)
    obtain ⟨t, ht, ht1, hts⟩ := move_on (hu1.tick 1)
    refine ⟨t, Big.block_append (l₁ := [_, _]) hu (Big.block_cons hite ht), ?_, ?_⟩
    · simpa [hx1, hx2, hb] using ht1
    · simp at hts; omega
  · have hne : (if x[I] then (1 : Int) else 0) ≠ (if x[P + I] then 1 else 0) := by
      cases h1 : x[I] <;> cases h2 : x[P + I] <;> simp_all
    have hc : Big (.op (.const 5 0)) (Lang.tick u 1) (exec (Op.const 5 0).instr (Lang.tick u 1)) :=
      Big.op _ _ (by simp [exec, State.next, hu1.status])
    have hite := Big.ite_ne_true (e := .skip) hu6 hu7 hne hc
    have hv : Is x P I (P + I) 0 (Lang.tick (exec (Op.const 5 0).instr (Lang.tick u 1)) 1) := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hu1
      constructor <;> simp_all [exec, State.next, State.cells?, setReg]
    obtain ⟨t, ht, ht1, hts⟩ := move_on hv
    refine ⟨t, Big.block_append (l₁ := [_, _]) hu (Big.block_cons hite ht), ?_, ?_⟩
    · have : ¬ x[I]? = x[P + I]? := by rw [hx1, hx2]; simpa using hb
      simpa [this] using ht1
    · simp [exec, State.next] at hts; omega

/-- `window` compares the word with the window at `P` from position `I` on. It
stops after the whole word, at `I' = 16`, or where the row ends, at
`P + I' = x.length`; the flag then says whether the cells so far agree. -/
theorem window_loop (x : List Bool) (P : Nat) :
    ∀ r I s, Is x P I (P + I) (if agree x P I then 1 else 0) s → I + r = 16 →
      P + I ≤ x.length →
      ∃ t I', Big (.fix windowBody) s t ∧
        Is x P I' (P + I') (if agree x P I' then 1 else 0) t ∧ P + I' ≤ x.length ∧
        (I' = 16 ∨ (I' < 16 ∧ P + I' = x.length)) ∧ t.steps ≤ s.steps + 10 * r + 3 := by
  intro r
  induction r with
  | zero =>
    intro I s hs hr hl
    have hI : I = 16 := by omega
    subst hI
    exact ⟨Lang.tick s 1, 16, Big.fix_done (Big.ite_ne_false hs.r3 hs.r8 rfl (Big.skip _)),
      hs.tick 1, hl, Or.inl rfl, by simp⟩
  | succ r ih =>
    intro I s hs hr hl
    have hI : (I : Int) ≠ 16 := by omega
    by_cases hJ : P + I = x.length
    · have hin := Big.ite_ne_false (t := Stmt.block (compareBit ++ [.again])) (hs.tick 1).r4
        (hs.tick 1).r1 (by rw [hJ]) (Big.skip _)
      refine ⟨_, I, Big.fix_done (Big.ite_ne_true hs.r3 hs.r8 hI hin),
        ((hs.tick 1).tick 1).tick 1, hl, Or.inr ⟨by omega, hJ⟩, by simp⟩
    · have hJ' : ((P + I : Nat) : Int) ≠ (x.length : Int) := by omega
      obtain ⟨u, hu, hu1, hus⟩ := compare_bit ((hs.tick 1).tick 1) (by omega)
      rw [flag_succ] at hu1
      have hin := BigK.ite_ne_true (e := .skip) (hs.tick 1).r4 (hs.tick 1).r1 hJ'
        (BigK.block_snoc hu (BigK.again _ hu1.status))
      have hbody := BigK.ite_ne_true (e := .skip) hs.r3 hs.r8 hI hin
      obtain ⟨t, I', ht, ht1, ht2, ht3, hts⟩ := ih (I + 1) _ (hu1.tick 1) (by omega) (by omega)
      refine ⟨t, I', Big.fix_again hbody ht, ht1, ht2, ht3, ?_⟩
      simp at hus hts; omega

/-- No window that starts before `P` matched. -/
def NoEarlier (x : List Bool) (P : Nat) : Prop := ∀ Q, 16 ≤ Q → Q < P → agree x Q 16 = false

/-- What holds at the top of `search`, trying the window at `P`. -/
structure AtSearch (x : List Bool) (P : Nat) (s : State) : Prop where
  is : ∃ I J S, Is x P I J S s
  lo : 16 ≤ P
  hi : P ≤ x.length
  none : NoEarlier x P

/-- The answer register at the end: 1 if found, 0 if not. -/
def Answered (x : List Bool) (t : State) : Prop :=
  (Found x ∧ t.regs 10 = .num 1) ∨ (¬ Found x ∧ t.regs 10 = .num 0)

/-- One round of `search`: it either stops with the right answer, or the window
at `P` was whole and did not match and it goes on at `P + 1`. -/
theorem search_round {x : List Bool} {P : Nat} {s : State} (h : AtSearch x P s) :
    ∃ u, u.steps ≤ s.steps + 170 ∧
      ((Big searchBody s u ∧ u.status = .running ∧ Answered x u) ∨
       (BigK searchBody s u true ∧ AtSearch x (P + 1) u ∧ P + 16 ≤ x.length)) := by
  obtain ⟨⟨I, J, S, hs⟩, hlo, hhi, hno⟩ := h
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u,
      Big (Stmt.block [.op (.const 3 0), .op (.copy 4 2), .op (.const 5 1)]) s u ∧
      Is x P 0 (P + 0) (if agree x P 0 then 1 else 0) u ∧ u.steps = s.steps + 3 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
    refine ⟨?t, ?big, ?is, ?st⟩
    case big => find_word_big
    case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg, agree]
    all_goals simp_all [exec, State.next, State.cells?, setReg]
  obtain ⟨t, I', ht, ht1, ht2, ht3, hts⟩ := window_loop x P 16 0 u hu1 rfl (by omega)
  have hstart : Big (Stmt.block startWindow) s t :=
    Big.block_append (l₁ := [_, _, _]) hu (Big.block_cons ht (Big.skip _))
  rcases ht3 with rfl | ⟨hI', hend⟩
  · -- a whole window
    by_cases hag : agree x P 16 = true
    · have hc : Big (.op (.const 10 1)) (Lang.tick (Lang.tick t 1) 1)
          (exec (Op.const 10 1).instr (Lang.tick (Lang.tick t 1) 1)) :=
        Big.op _ _ (by simp [exec, State.next, ht1.status])
      have hin := Big.ite_eq_true (e := .seq (.op (.inc 2)) .again) (ht1.tick 1).r5 (ht1.tick 1).r9
        (by simp [hag]) hc
      have hdec : Big decideWindow t _ := Big.ite_eq_true (e := .skip) ht1.r3 ht1.r8 rfl hin
      refine ⟨_, ?_, Or.inl ⟨BigK.block_snoc hstart hdec, ?_, Or.inl ⟨⟨P, hlo, ht2, hag⟩, ?_⟩⟩⟩
      · simp [exec, State.next]; omega
      · simp [exec, State.next, ht1.status]
      · simp [exec, State.next, setReg]
    · have hag' : agree x P 16 = false := by simpa using hag
      obtain ⟨v, hv, hv1, hvs⟩ : ∃ v, Big (.op (.inc 2)) (Lang.tick (Lang.tick t 1) 1) v ∧
          Is x (P + 1) 16 (P + 16) 0 v ∧ v.steps = t.steps + 3 := by
        have g := (ht1.tick 1).tick 1
        simp only [hag', Bool.false_eq_true, ite_false] at g
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := g
        refine ⟨_, Big.op _ _ (by simp_all [exec, State.next]), ?_, ?_⟩
        · constructor <;> simp_all [exec, State.next, State.cells?, setReg]
        · simp_all [exec, State.next]
      have hin := BigK.ite_eq_false (t := .op (.const 10 1)) (ht1.tick 1).r5 (ht1.tick 1).r9
        (by simp [hag']) (BigK.seq hv (BigK.again _ hv1.status))
      have hdec : BigK decideWindow t _ true :=
        BigK.ite_eq_true (e := .skip) ht1.r3 ht1.r8 rfl hin
      refine ⟨_, ?_, Or.inr ⟨BigK.block_snoc hstart hdec, ⟨⟨_, _, _, hv1.tick 1⟩, by omega,
        by omega, ?_⟩, ht2⟩⟩
      · simp at hvs ⊢; omega
      · intro Q hQ hQP
        rcases Nat.lt_succ_iff_lt_or_eq.mp hQP with hQP | rfl
        · exact hno Q hQ hQP
        · exact hag'
  · -- the row ended inside the window: no window from `P` on fits
    have hne : ((I' : Nat) : Int) ≠ 16 := by omega
    have hdec : Big decideWindow t _ :=
      Big.ite_eq_false (t := .ite (.eq 5 9) (.op (.const 10 1)) (.seq (.op (.inc 2)) .again))
        ht1.r3 ht1.r8 hne (Big.skip _)
    refine ⟨_, ?_, Or.inl ⟨BigK.block_snoc hstart hdec, by simp [ht1.status], Or.inr ⟨?_, ?_⟩⟩⟩
    · simp; omega
    · rintro ⟨Q, hQ, hQl, hag⟩
      have hQP : Q < P := by omega
      rw [hno Q hQ hQP] at hag
      exact Bool.false_ne_true hag
    · simpa using ht1.r10

/-- `search` tries the windows from `P` on, `k` being the cells left. -/
theorem search_loop (x : List Bool) :
    ∀ k P s, AtSearch x P s → x.length - P = k →
      ∃ t, Big (.fix searchBody) s t ∧ t.status = .running ∧ Answered x t ∧
        t.steps ≤ s.steps + 170 * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro P s hs hk
    obtain ⟨u, hus, hu | ⟨-, -, hl⟩⟩ := search_round hs
    · exact ⟨u, Big.fix_done hu.1, hu.2.1, hu.2.2, by omega⟩
    · omega
  | succ k ih =>
    intro P s hs hk
    obtain ⟨u, hus, hu | ⟨hu, hu1, -⟩⟩ := search_round hs
    · exact ⟨u, Big.fix_done hu.1, hu.2.1, hu.2.2, by omega⟩
    · obtain ⟨t, ht, ht1, ht2, hts⟩ := ih (P + 1) u hu1 (by omega)
      exact ⟨t, Big.fix_again hu ht, ht1, ht2, by rw [Nat.mul_succ] at hts ⊢; omega⟩

/-- The state after the program's ten definitions: `search` is about to try the
first window, at cell 16. -/
theorem setup (x : List Bool) (hx : 16 ≤ x.length) :
    ∃ s, Big (Stmt.block defs) (rowInit x) s ∧ AtSearch x 16 s ∧ s.steps = 10 := by
  refine ⟨?s, ?big, ⟨⟨0, 0, 0, ?is⟩, Nat.le_refl _, hx, fun Q h1 h2 => by omega⟩, ?st⟩
  case big => simp only [defs]; find_word_big <;> simp [rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]
  case is =>
    constructor <;> simp [rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]
  case st => simp [rowInit, State.init, rowRegs, exec, State.next, State.cells?, setReg]

/-- The reference program answers every word of 16 bits and text of length `n`
in at most `170 n + 182` steps. -/
theorem reference_spec (word text : List Bool) (hw : word.length = 16) :
    ∃ f, (run reference.code f (init word text)).status = .halted ∧
      (run reference.code f (init word text)).steps ≤ 170 * text.length + 182 ∧
      Correct word text (run reference.code f (init word text)) := by
  have hx : 16 ≤ (word ++ text).length := by simp [hw]
  obtain ⟨s, hs, hs1, hss⟩ := setup (word ++ text) hx
  obtain ⟨t, ht, ht1, ht2, hts⟩ := search_loop (word ++ text) _ 16 s hs1 rfl
  have hb : Big reference.main (init word text) (exec (Op.copy 0 10).instr t) := by
    rw [reference_main]
    exact Big.seq (Big.block_append hs (Big.block_cons ht (Big.skip _)))
      (Big.op _ _ (by simp [exec, State.next, ht1]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have h1 : (exec (Op.copy 0 10).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    have h2 : (word ++ text).length - 16 = text.length := by simp [hw]
    rw [h2] at hts
    omega
  · have h0 : (run reference.code f (init word text)).regs 0 = t.regs 10 := by
      simp [hfr, exec, State.next, setReg]
    rcases ht2 with ⟨hF, h10⟩ | ⟨hF, h10⟩
    · exact answers_of_true ((found_iff word text hw).mp hF) (by rw [h0, h10])
    · exact answers_of_false (fun h => hF ((found_iff word text hw).mpr h)) (by rw [h0, h10])

end BetterBound.Problems.FindWord
