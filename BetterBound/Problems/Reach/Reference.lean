import BetterBound.SchemeSyntax
import BetterBound.Encoding
import BetterBound.Problems.Reach.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `reach`

A plain, slow program for the question: can you drive from town 0 to town
v − 1? This file uses only Lean's core library.

It counts the leading 1s of its input to learn v, the number of towns, and
makes a vector `seen` of v cells, all 0, with cell 0 set to 1: town 0 is where
you start. Then it makes exactly v sweeps over the grid of roads. A sweep goes
through every road position, row i, column j, in order, and whenever town i is
seen and there is a road from i to j, it marks town j as seen. At the end it
answers whether the last town is seen. The work grows with v³. It never stops
early, even when a sweep changes nothing; that, and much else, is left for
visitors.

Why v sweeps are enough: a sweep follows every road out of every town that was
seen when it started. So a sweep either changes nothing, and then the seen
towns are closed under roads and hold every town you can reach, or it marks at
least one more town. There are only v towns, so after v sweeps every reachable
town is seen (`Progress`). Only reachable towns are ever marked (`Sound`). This
counting argument stands in for the one about shortest drives, and needs no
drives of bounded length.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the
order the program names it: 0 `row`, the input; 1 `v`; 2 `bit`; 3 `one`;
4 `zero`; 5 `seen`, the vector of seen towns; 6 `left`, the sweeps still to
make; 7 `i`, the row; 8 `j`, the column; 9 `pos`, the position of road (i, j)
in the input, kept as a running counter; 10 `from`, whether town i was seen
when its row started; 11 `road`, the bit read; 12 `last`; 13 `answer`.
-/

namespace BetterBound.Problems.Reach

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts about lists of bits -/

/-- The number of 1s in a list of bits. -/
def ones : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

theorem ones_le_length : ∀ l : List Bool, ones l ≤ l.length
  | [] => Nat.le_refl _
  | b :: bs => by
    have := ones_le_length bs
    simp only [ones, List.length_cons]; split <;> omega

/-- Every 1 of `a` is a 1 of `b`. -/
def Grows (a b : List Bool) : Prop := ∀ j : Nat, a[j]? = some true → b[j]? = some true

theorem Grows.refl (a : List Bool) : Grows a a := fun _ h => h

theorem Grows.trans {a b c : List Bool} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c :=
  fun j h => h₂ j (h₁ j h)

/-- Setting a cell to 1 keeps every 1. -/
theorem Grows.set (a : List Bool) (j : Nat) : Grows a (a.set j true) := by
  intro k hk
  rw [List.getElem?_set]
  split
  · next h =>
    subst h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hk
    simp [hlt]
  · exact hk

theorem Grows.tail {x y : Bool} {a b : List Bool} (h : Grows (x :: a) (y :: b)) : Grows a b :=
  fun j hj => h (j + 1) hj

/-- Turning 0s into 1s never lowers the count of 1s, and raises it unless
nothing changed. -/
theorem ones_lt_of_grows : ∀ (a b : List Bool), a.length = b.length → Grows a b →
    ones a ≤ ones b ∧ (a ≠ b → ones a < ones b)
  | [], [], _, _ => ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hl, hg => by
    obtain ⟨ih₁, ih₂⟩ := ones_lt_of_grows a b (by simpa using hl) hg.tail
    have h0 : x = true → y = true := fun hx => by simpa using hg 0 (by simp [hx])
    simp only [ones]
    refine ⟨?_, fun hne => ?_⟩
    · cases x <;> cases y <;> simp_all <;> omega
    · by_cases hab : a = b
      · subst hab
        cases x <;> cases y <;> simp_all
      · have := ih₂ hab
        cases x <;> cases y <;> simp_all <;> omega

/-- Multiplying out the bound on the sweeps. -/
theorem cube_expand (n : Nat) :
    n * (8 * n * n + 6 * n + 7) = 8 * n * n * n + 6 * n * n + 7 * n := by
  rw [Nat.left_distrib, Nat.left_distrib, Nat.mul_comm n (8 * n * n), Nat.mul_comm n (6 * n),
    Nat.mul_comm n 7]

/-! ## Driving -/

section Driving

variable {v : Nat} {roads : List Bool}

/-- A drive followed by one more road is a drive. -/
theorem Drive.snoc {a b c : Nat} (h : Drive v roads a b) (hr : Road v roads b c) :
    Drive v roads a c := by
  induction h with
  | here a => exact .road hr (.here c)
  | road h₁ _ ih => exact .road h₁ (ih hr)

/-- A set of towns that every road out of it leads back into holds every town
you can drive to from one of its towns. -/
theorem Drive.closed {sn : List Bool}
    (hc : ∀ a b, Road v roads a b → sn[a]? = some true → sn[b]? = some true)
    {a c : Nat} (h : Drive v roads a c) (ha : sn[a]? = some true) : sn[c]? = some true := by
  induction h with
  | here => exact ha
  | road hr _ ih => exact ih (hc _ _ hr ha)

end Driving


/-! ## The program -/

/-- The reference program: count the towns, then make exactly `v` sweeps over
the roads, and answer whether the last town is seen. -/
def reference : Scheme.Program := scheme! "
(define (reach row)
  (define v 0)
  (define bit 0)
  (define one 1)
  (define zero 0)
  (define seen 0)
  (define left 0)
  (define i 0)
  (define j 0)
  (define pos 0)
  (define from 0)
  (define road 0)
  (define last 0)
  (define answer 0)
  ; v := the number of 1s before the first 0
  (define (count)
    (set! bit (vector-ref row v))
    (if (= bit one)
        (begin
          (set! v (+ v 1))
          (count))))
  ; go along row i: for each town j with a road from i, if i is seen, so is j
  (define (columns)
    (if (not (= j v))
        (begin
          (if (= from one)
              (begin
                (set! road (vector-ref row pos))
                (if (= road one)
                    (vector-set! seen j one))))
          (set! j (+ j 1))
          (set! pos (+ pos 1))
          (columns))))
  ; one sweep: every row in turn
  (define (rows)
    (if (not (= i v))
        (begin
          (set! from (vector-ref seen i))
          (set! j 0)
          (columns)
          (set! i (+ i 1))
          (rows))))
  ; v sweeps
  (define (sweeps)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! i 0)
          (set! pos (+ v 1))
          (rows)
          (sweeps))))
  (count)
  (set! seen (make-vector v 0))
  (vector-set! seen zero one)
  (set! left v)
  (sweeps)
  (set! last (- v 1))
  (set! answer (vector-ref seen last))
  answer)"

/-! ## What it translates to -/

/-- `count`: read the bit at `v`, and go on while it is 1. -/
def countLoop : Stmt :=
  .fix (.seq (.op (.read 2 0 1)) (.ite (.eq 2 3) (.seq (.op (.inc 1)) .again) .skip))

/-- The inner `if` of `columns`: if town `i` was seen, follow road (i, j). -/
def colIf : Stmt :=
  .ite (.eq 10 3) (.seq (.op (.read 11 0 9)) (.ite (.eq 11 3) (.op (.write 5 8 3)) .skip)) .skip

/-- One round of `columns`. -/
def colBody : Stmt :=
  .ite (.ne 8 1) (.seq colIf (.seq (.op (.inc 8)) (.seq (.op (.inc 9)) .again))) .skip

/-- `columns`. -/
def colLoop : Stmt := .fix colBody

/-- One round of `rows`. -/
def rowsBody : Stmt :=
  .ite (.ne 7 1) (.seq (.op (.read 10 5 7)) (.seq (.op (.const 8 0))
    (.seq colLoop (.seq (.op (.inc 7)) .again)))) .skip

/-- `rows`: one sweep. -/
def rowsLoop : Stmt := .fix rowsBody

/-- One round of `sweeps`. -/
def sweepsBody : Stmt :=
  .ite (.ne 6 4) (.seq (.op (.dec 6)) (.seq (.op (.const 7 0))
    (.seq (.seq (.op (.copy 9 1)) (.op (.inc 9))) (.seq rowsLoop .again)))) .skip

/-- `sweeps`. -/
def sweepsLoop : Stmt := .fix sweepsBody

/-- The program's thirteen definitions. -/
def defs : List Stmt := [.op (.const 1 0), .op (.const 2 0), .op (.const 3 1), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0), .op (.const 12 0), .op (.const 13 0)]

/-- The forms of the body, after the definitions. -/
def body : List Stmt := [countLoop, .op (.mkvec 5 1), .op (.write 5 4 3), .op (.copy 6 1),
  sweepsLoop, .seq (.op (.copy 12 1)) (.op (.dec 12)), .op (.read 13 5 12)]

theorem reference_main : reference.main = .seq (Stmt.block (defs ++ body)) (.op (.copy 0 13)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## The input row -/

/-- The row the program gets: `v` 1s, a 0, then the grid of roads. -/
def rowOf (v : Nat) (roads : List Bool) : List Bool := List.replicate v true ++ false :: roads

theorem rowOf_lt {v k : Nat} (roads : List Bool) (h : k < v) : (rowOf v roads)[k]? = some true := by
  rw [rowOf, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem rowOf_v (v : Nat) (roads : List Bool) : (rowOf v roads)[v]? = some false := by
  rw [rowOf, List.getElem?_append_right (by simp)]
  simp

theorem rowOf_road (v k : Nat) (roads : List Bool) :
    (rowOf v roads)[v + 1 + k]? = roads[k]? := by
  rw [rowOf, List.getElem?_append_right (by simp; omega)]
  simp [show v + 1 + k - v = k + 1 by omega]

/-- Road (i, j) is inside the grid. -/
theorem cell_lt {v i j : Nat} (hi : i < v) (hj : j < v) : i * v + j < v * v := by
  have : (i + 1) * v ≤ v * v := Nat.mul_le_mul_right v hi
  rw [Nat.succ_mul] at this
  omega

/-! ## What a sweep does, on lists

`sn` is the list of seen towns: `sn[j]? = some true` when town `j` is seen. -/

section Sweeps

variable {v : Nat} {roads : List Bool}

/-- Every seen town can be reached from town 0. -/
def Sound (v : Nat) (roads sn : List Bool) : Prop :=
  ∀ j : Nat, sn[j]? = some true → Drive v roads 0 j

/-- Every town that can be reached from town 0 is seen. -/
def Complete (v : Nat) (roads sn : List Bool) : Prop :=
  ∀ j : Nat, Drive v roads 0 j → sn[j]? = some true

/-- In a sweep that started with the seen towns `S₀`, every road from a town of
`S₀` in a row before `i`, or in row `i` before column `j`, has been followed. -/
def Followed (v : Nat) (roads S₀ sn : List Bool) (i j : Nat) : Prop :=
  ∀ a b : Nat, Road v roads a b → S₀[a]? = some true → (a < i ∨ (a = i ∧ b < j)) →
    sn[b]? = some true

/-- What holds of the seen towns in the middle of a sweep that started with
`S₀`, at row `i`, column `j`. -/
structure Good (v : Nat) (roads S₀ sn : List Bool) (i j : Nat) : Prop where
  len : sn.length = v
  sound : Sound v roads sn
  grows : Grows S₀ sn
  followed : Followed v roads S₀ sn i j

/-- After `r` sweeps, either every reachable town is seen, or at least `r + 1`
towns are. -/
def Progress (v : Nat) (roads sn : List Bool) (r : Nat) : Prop :=
  Complete v roads sn ∨ r + 1 ≤ ones sn

/-- What one step of `columns` does: if `from` is 1 and the road bit is 1, it
marks town `j`. -/
def mark (F : Nat) (b : Bool) (sn : List Bool) (j : Nat) : List Bool :=
  if F = 1 ∧ b = true then sn.set j true else sn

theorem Good.start {S₀ : List Bool} (hl : S₀.length = v) (hs : Sound v roads S₀) :
    Good v roads S₀ S₀ 0 0 :=
  ⟨hl, hs, Grows.refl _, fun _ _ _ _ h => by omega⟩

/-- One step of `columns` keeps `Good`. -/
theorem Good.marked {S₀ sn : List Bool} {i j F : Nat} {b : Bool} (h : Good v roads S₀ sn i j)
    (hi : i < v) (hj : j < v) (hF₁ : F = 1 → Drive v roads 0 i)
    (hF₂ : S₀[i]? = some true → F = 1) (hb : roads[i * v + j]? = some b) :
    Good v roads S₀ (mark F b sn j) i (j + 1) := by
  obtain ⟨hlen, hsound, hgrows, hfol⟩ := h
  have hgm : Grows sn (mark F b sn j) := by
    unfold mark; split
    · exact Grows.set sn j
    · exact Grows.refl sn
  refine ⟨?_, ?_, hgrows.trans hgm, ?_⟩
  · unfold mark; split <;> simp [hlen]
  · intro k hk
    unfold mark at hk
    split at hk
    · next hc =>
      obtain ⟨hF, hbt⟩ := hc
      rw [List.getElem?_set] at hk
      split at hk
      · next he =>
        subst he
        exact (hF₁ hF).snoc ⟨hi, hj, by rw [hb, hbt]⟩
      · exact hsound k hk
    · exact hsound k hk
  · intro a c hr ha hac
    rcases hac with hlt | ⟨rfl, hc⟩
    · exact hgm c (hfol a c hr ha (Or.inl hlt))
    · by_cases hcj : c < j
      · exact hgm c (hfol a c hr ha (Or.inr ⟨rfl, hcj⟩))
      · have hcj' : c = j := by omega
        subst hcj'
        have hF := hF₂ ha
        have hbt : b = true := by
          have := hr.2.2; rw [hb] at this; simpa using this
        simp [mark, hF, hbt, List.getElem?_set, hlen, hj]

/-- The end of a row is the start of the next. -/
theorem Good.next_row {S₀ sn : List Bool} {i : Nat} (h : Good v roads S₀ sn i v) :
    Good v roads S₀ sn (i + 1) 0 := by
  refine ⟨h.len, h.sound, h.grows, fun a b hr ha hab => h.followed a b hr ha ?_⟩
  have := hr.2.1
  omega

/-- A whole sweep makes progress. -/
theorem Progress.sweep {S₀ sn : List Bool} {r : Nat} (hp : Progress v roads S₀ r)
    (hl : S₀.length = v) (h0 : S₀[0]? = some true) (h : Good v roads S₀ sn v 0) :
    Progress v roads sn (r + 1) := by
  rcases hp with hc | hn
  · exact Or.inl fun j hj => h.grows j (hc j hj)
  · by_cases he : S₀ = sn
    · subst he
      refine Or.inl fun j hj => Drive.closed (fun a b hr ha => ?_) hj h0
      exact h.followed a b hr ha (Or.inl hr.1)
    · have := (ones_lt_of_grows S₀ sn (by rw [hl, h.len]) h.grows).2 he
      exact Or.inr (by omega)

/-- After `v` sweeps, every reachable town is seen. -/
theorem Progress.complete {sn : List Bool} (hp : Progress v roads sn v) (hl : sn.length = v) :
    Complete v roads sn := by
  rcases hp with hc | hn
  · exact hc
  · have := ones_le_length sn
    omega

end Sweeps

/-! ## Whole numbers in the proofs

The machine's numbers are integers. These rules keep casts outside, as
`↑(a + b)`, so that `Int.toNat` of a register comes out as the natural number
again (as in `SortBytes/Swaps.lean`). -/

theorem pull_add_one (a : Nat) : (a : Int) + 1 = ((a + 1 : Nat) : Int) := by omega
theorem pull_sub_one (a : Nat) : ((a + 1 : Nat) : Int) - 1 = (a : Int) := by omega
theorem pull_ite (c : Prop) [Decidable c] :
    (if c then (1 : Int) else 0) = ((if c then 1 else 0 : Nat) : Int) := by
  split <;> rfl
theorem natCast_eq_one (n : Nat) : (n : Int) = 1 ↔ n = 1 := by omega

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg pull_add_one pull_sub_one pull_ite natCast_eq_one

/-! ## The sweeps, on the machine -/

/-- What the program keeps in its registers once `seen` is made: the input row
in vector 0 and the seen towns `sn` in vector 1, `left` = `L`, `i` = `I`,
`j` = `J`, `pos` = `P` and `from` = `F`. -/
structure Is (v : Nat) (roads sn : List Bool) (L I J P F : Nat) (s : State) : Prop where
  status : s.status = .running
  heap : s.heap = [rowOf v roads, sn]
  r0 : s.regs 0 = .vec 0
  r1 : s.regs 1 = .num v
  r3 : s.regs 3 = .num 1
  r4 : s.regs 4 = .num 0
  r5 : s.regs 5 = .vec 1
  r6 : s.regs 6 = .num L
  r7 : s.regs 7 = .num I
  r8 : s.regs 8 = .num J
  r9 : s.regs 9 = .num P
  r10 : s.regs 10 = .num F

theorem Is.tick {v : Nat} {roads sn : List Bool} {L I J P F : Nat} {s : State}
    (h : Is v roads sn L I J P F s) (k : Nat) : Is v roads sn L I J P F (Lang.tick s k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The inner `if` of `columns`, at road position `P` whose bit is `b`. -/
theorem colIf_spec {v : Nat} {roads sn : List Bool} {L I J P F : Nat} {b : Bool} {s : State}
    (hs : Is v roads sn L I J P F s) (hJ : J < sn.length) (hb : (rowOf v roads)[P]? = some b) :
    ∃ u, Big colIf s u ∧ Is v roads (mark F b sn J) L I J P F u ∧ u.steps ≤ s.steps + 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  by_cases hF : F = 1
  · subst hF
    have h12' : s.regs 10 = .num 1 := by simpa using h12
    cases b
    · refine ⟨_, Big.ite_eq_true (m := 1) (n := 1) h12' h5 rfl
        (Big.seq (Big.op _ _ ?_) (Big.ite_eq_false (m := 0) (n := 1) ?_ ?_ (by decide)
          (Big.skip _))), ?_, ?_⟩
      all_goals try simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12', hb, hJ]
      constructor <;>
          simp [exec, State.next, State.cells?, setReg, mark, h1, h2, h3, h4, h5, h6, h7, h8,
            h9, h10, h11, h12', hb, hJ]
    · refine ⟨_, Big.ite_eq_true (m := 1) (n := 1) h12' h5 rfl
        (Big.seq (Big.op _ _ ?_) (Big.ite_eq_true (m := 1) (n := 1) ?_ ?_ rfl
          (Big.op _ _ ?_))), ?_, ?_⟩
      all_goals try simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12', hb, hJ]
      constructor <;>
          simp [exec, State.next, State.cells?, setReg, mark, h1, h2, h3, h4, h5, h6, h7, h8,
            h9, h10, h11, h12', hb, hJ]
  · refine ⟨_, Big.ite_eq_false (m := F) (n := 1) h12 h5 (by omega) (Big.skip _), ?_, ?_⟩
    · have : mark F b sn J = sn := by simp [mark, hF]
      rw [this]
      exact (Is.tick ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ 1).tick 1
    · simp

/-- One round of `columns`. -/
theorem col_round {v : Nat} {roads sn : List Bool} {L I J P F : Nat} {b : Bool} {s : State}
    (hs : Is v roads sn L I J P F s) (hJ : J < v) (hlen : sn.length = v)
    (hb : (rowOf v roads)[P]? = some b) :
    ∃ u, BigK colBody s u true ∧ Is v roads (mark F b sn J) L I (J + 1) (P + 1) F u ∧
      u.steps ≤ s.steps + 8 := by
  obtain ⟨u, hu, hu1, hus⟩ := colIf_spec (hs.tick 1) (by omega) hb
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hu1
  refine ⟨_, BigK.ite_ne_true hs.r8 hs.r1 (by omega) (BigK.seq hu (BigK.seq (BigK.op _ _ ?_)
    (BigK.seq (BigK.op _ _ ?_) (BigK.again _ ?_)))), ?_, ?_⟩
  · simp [exec, State.next, g1, g10]
  · simp [exec, State.next, setReg, g1, g10, g11]
  · simp [exec, State.next, setReg, g1, g10, g11]
  · constructor <;> simp [exec, State.next, setReg, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10,
      g11, g12]
  · simp [exec, State.next, setReg, g10, g11]
    simp at hus
    omega

/-- `columns` goes along row `I` from column `J` to the end. `F` is what `from`
holds: 1 only if town `I` is reachable, and 1 if it was seen when the sweep
started. -/
theorem col_loop {v : Nat} {roads S₀ : List Bool} {L I F : Nat} (hI : I < v)
    (hr : roads.length = v * v) (hF₁ : F = 1 → Drive v roads 0 I)
    (hF₂ : S₀[I]? = some true → F = 1) :
    ∀ d J sn P s, J + d = v → Is v roads sn L I J P F s → P = v + 1 + (I * v + J) →
      Good v roads S₀ sn I J →
      ∃ t sn', Big colLoop s t ∧ Is v roads sn' L I v (P + d) F t ∧ Good v roads S₀ sn' I v ∧
        t.steps ≤ s.steps + 8 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro J sn P s hJ hs _ hg
    have hJv : J = v := by omega
    subst hJv
    exact ⟨Lang.tick s 1, sn, Big.fix_done (Big.ite_ne_false hs.r8 hs.r1 rfl (Big.skip _)),
      hs.tick 1, hg, by simp⟩
  | succ d ih =>
    intro J sn P s hJ hs hP hg
    have hJv : J < v := by omega
    have hk := cell_lt hI hJv
    have hb : (rowOf v roads)[P]? = some (roads[I * v + J]'(by omega)) := by
      rw [hP, rowOf_road, List.getElem?_eq_getElem]
    obtain ⟨u, hu, hu1, hus⟩ := col_round hs hJv hg.len hb
    have hg' := hg.marked hI hJv hF₁ hF₂ (List.getElem?_eq_getElem (by omega))
    obtain ⟨t, sn', ht, ht1, ht2, hts⟩ := ih (J + 1) _ (P + 1) u (by omega) hu1 (by omega) hg'
    refine ⟨t, sn', Big.fix_again hu ht, by rwa [show P + (d + 1) = P + 1 + d by omega], ht2,
      by omega⟩

/-- One round of `rows`: row `I`. -/
theorem rows_round {v : Nat} {roads S₀ sn : List Bool} {L I J P F : Nat} {s : State}
    (hI : I < v) (hr : roads.length = v * v) (hs : Is v roads sn L I J P F s)
    (hP : P = v + 1 + I * v) (hg : Good v roads S₀ sn I 0) :
    ∃ u sn' F', BigK rowsBody s u true ∧ Is v roads sn' L (I + 1) v (v + 1 + (I + 1) * v) F' u ∧
      Good v roads S₀ sn' (I + 1) 0 ∧ u.steps ≤ s.steps + (8 * v + 6) := by
  have hIl : I < sn.length := by rw [hg.len]; exact hI
  obtain ⟨c, hc⟩ : ∃ c, sn[I]? = some c := ⟨_, List.getElem?_eq_getElem hIl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  -- `from` := seen[I], `j` := 0
  obtain ⟨w₁, hw₁, w, hw, hw1, hws⟩ : ∃ w₁, Big (.op (.read 10 5 7)) (Lang.tick s 1) w₁ ∧
      ∃ w, Big (.op (.const 8 0)) w₁ w ∧ Is v roads sn L I 0 P (if c then 1 else 0) w ∧
      w.steps = s.steps + 3 := by
    refine ⟨_, Big.op _ _ ?_, _, Big.op _ _ ?_, ?_, ?_⟩
    all_goals try simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, hc]
    constructor <;> simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, hc]
  have hF₁ : (if c then 1 else 0) = 1 → Drive v roads 0 I := by
    intro h; cases c
    · simp at h
    · exact hg.sound I hc
  have hF₂ : S₀[I]? = some true → (if c then 1 else 0) = 1 := by
    intro h; have := hg.grows I h; rw [hc] at this; simp at this; simp [this]
  obtain ⟨t, sn', ht, ht1, ht2, hts⟩ := col_loop hI hr hF₁ hF₂ v 0 sn P w (by omega) hw1
    (by omega) hg
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := ht1
  have hPv : P + v = v + 1 + (I + 1) * v := by rw [hP, Nat.succ_mul]; omega
  refine ⟨_, sn', if c then 1 else 0, BigK.ite_ne_true h9 h4 (by omega) (BigK.seq hw₁ (BigK.seq hw (BigK.seq ht
    (BigK.seq (BigK.op _ _ ?_) (BigK.again _ ?_))))), ?_, ht2.next_row, ?_⟩
  · simp [exec, State.next, g1, g9]
  · simp [exec, State.next, setReg, g1, g9]
  · rw [← hPv]
    constructor <;> simp [exec, State.next, setReg, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10,
      g11, g12]
  · simp [exec, State.next, setReg, g9]
    omega

/-- `rows`: a whole sweep, from row `I` on. -/
theorem rows_loop {v : Nat} {roads S₀ : List Bool} {L : Nat} (hr : roads.length = v * v) :
    ∀ d I sn J P F s, I + d = v → Is v roads sn L I J P F s → P = v + 1 + I * v →
      Good v roads S₀ sn I 0 →
      ∃ t sn' J' P' F', Big rowsLoop s t ∧ Is v roads sn' L v J' P' F' t ∧
        Good v roads S₀ sn' v 0 ∧ t.steps ≤ s.steps + d * (8 * v + 6) + 1 := by
  intro d
  induction d with
  | zero =>
    intro I sn J P F s hI hs _ hg
    have hIv : I = v := by omega
    subst hIv
    exact ⟨Lang.tick s 1, sn, J, P, F,
      Big.fix_done (Big.ite_ne_false hs.r7 hs.r1 rfl (Big.skip _)), hs.tick 1, hg, by simp⟩
  | succ d ih =>
    intro I sn J P F s hI hs hP hg
    obtain ⟨u, sn₁, F₁, hu, hu1, hu2, hus⟩ := rows_round (by omega) hr hs hP hg
    obtain ⟨t, sn', J', P', F', ht, ht1, ht2, hts⟩ :=
      ih (I + 1) sn₁ v _ F₁ u (by omega) hu1 rfl hu2
    refine ⟨t, sn', J', P', F', Big.fix_again hu ht, ht1, ht2, ?_⟩
    rw [Nat.succ_mul]
    omega

/-- One round of `sweeps`: one more sweep. -/
theorem sweeps_round {v : Nat} {roads sn : List Bool} {L I J P F r : Nat} {s : State}
    (hr : roads.length = v * v) (hs : Is v roads sn (L + 1) I J P F s) (hl : sn.length = v)
    (h0 : sn[0]? = some true) (hsound : Sound v roads sn) (hp : Progress v roads sn r) :
    ∃ u sn' I' J' P' F', BigK sweepsBody s u true ∧ Is v roads sn' L I' J' P' F' u ∧
      sn'.length = v ∧ sn'[0]? = some true ∧ Sound v roads sn' ∧ Progress v roads sn' (r + 1) ∧
      u.steps ≤ s.steps + (8 * v * v + 6 * v + 7) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  obtain ⟨w₁, hw₁, w₂, hw₂, w, hw, hw1, hws⟩ : ∃ w₁, Big (.op (.dec 6)) (Lang.tick s 1) w₁ ∧
      ∃ w₂, Big (.op (.const 7 0)) w₁ w₂ ∧ ∃ w, Big (.seq (.op (.copy 9 1)) (.op (.inc 9))) w₂ w ∧
      Is v roads sn L 0 J (v + 1) F w ∧ w.steps = s.steps + 5 := by
    refine ⟨_, Big.op _ _ ?_, _, Big.op _ _ ?_, _, Big.seq (Big.op _ _ ?_) (Big.op _ _ ?_), ?_, ?_⟩
    all_goals try simp [exec, State.next, setReg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12]
    constructor <;> simp [exec, State.next, setReg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12]
  obtain ⟨t, sn', J', P', F', ht, ht1, ht2, hts⟩ :=
    rows_loop (S₀ := sn) hr v 0 sn J (v + 1) F w (by omega) hw1 (by simp) (Good.start hl hsound)
  have hbody : BigK sweepsBody s (Lang.tick t 1) true :=
    BigK.ite_ne_true h8 h6 (by omega) (BigK.seq hw₁ (BigK.seq hw₂ (BigK.seq hw
      (BigK.seq ht (BigK.again _ ht1.status)))))
  refine ⟨_, sn', v, J', P', F', hbody, ht1.tick 1, ht2.len, ht2.grows 0 h0, ht2.sound,
    hp.sweep hl h0 ht2, ?_⟩
  simp
  have : v * (8 * v + 6) = 8 * v * v + 6 * v := by
    rw [Nat.mul_add, Nat.mul_comm v 6, ← Nat.mul_assoc, Nat.mul_comm v 8]
  omega

/-- `sweeps`: `d` more sweeps, after `r` already made. -/
theorem sweeps_loop {v : Nat} {roads : List Bool} (hr : roads.length = v * v) :
    ∀ d r sn I J P F s, r + d = v → Is v roads sn d I J P F s → sn.length = v →
      sn[0]? = some true → Sound v roads sn → Progress v roads sn r →
      ∃ t sn' I' J' P' F', Big sweepsLoop s t ∧ Is v roads sn' 0 I' J' P' F' t ∧
        sn'.length = v ∧ Sound v roads sn' ∧ Complete v roads sn' ∧
        t.steps ≤ s.steps + d * (8 * v * v + 6 * v + 7) + 1 := by
  intro d
  induction d with
  | zero =>
    intro r sn I J P F s hd hs hl _ hsound hp
    have hrv : r = v := by omega
    subst hrv
    exact ⟨Lang.tick s 1, sn, I, J, P, F,
      Big.fix_done (Big.ite_ne_false hs.r6 hs.r4 rfl (Big.skip _)), hs.tick 1, hl, hsound,
      hp.complete hl, by simp⟩
  | succ d ih =>
    intro r sn I J P F s hd hs hl h0 hsound hp
    obtain ⟨u, sn₁, I₁, J₁, P₁, F₁, hu, hu1, hu2, hu3, hu4, hu5, hus⟩ :=
      sweeps_round hr hs hl h0 hsound hp
    obtain ⟨t, sn', I', J', P', F', ht, ht1, ht2, ht3, ht4, hts⟩ :=
      ih (r + 1) sn₁ I₁ J₁ P₁ F₁ u (by omega) hu1 hu2 hu3 hu4 hu5
    refine ⟨t, sn', I', J', P', F', Big.fix_again hu ht, ht1, ht2, ht3, ht4, ?_⟩
    rw [Nat.succ_mul]
    omega

/-! ## Counting the towns -/

/-- `count` reads the leading 1s from position `k` on, and leaves `v` in
register 1. It changes no register but 1 and 2. -/
theorem count_loop (v : Nat) (roads : List Bool) :
    ∀ d k s, k + d = v → s.status = .running → s.heap = [rowOf v roads] →
      s.regs 0 = .vec 0 → s.regs 1 = .num k → s.regs 3 = .num 1 →
      ∃ t, Big countLoop s t ∧ t.status = .running ∧ t.heap = [rowOf v roads] ∧
        t.regs 1 = .num v ∧ (∀ r, r ≠ 1 → r ≠ 2 → t.regs r = s.regs r) ∧
        t.steps = s.steps + 4 * d + 3 := by
  intro d
  induction d with
  | zero =>
    intro k s hk h1 h2 h3 h4 h5
    have hkv : k = v := by omega
    subst hkv
    have hrd := rowOf_v k roads
    refine ⟨_, Big.fix_done (Big.seq (Big.op _ _ ?_) (Big.ite_eq_false (m := 0) (n := 1) ?_ ?_
      (by decide) (Big.skip _))), ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, hrd]
    intro r hr1 hr2; simp [hr2]
  | succ d ih =>
    intro k s hk h1 h2 h3 h4 h5
    have hrd := rowOf_lt roads (show k < v by omega)
    obtain ⟨u, hu, u1, u2, u3, u4, u5, u6, us⟩ : ∃ u, BigK (.seq (.op (.read 2 0 1))
        (.ite (.eq 2 3) (.seq (.op (.inc 1)) .again) .skip)) s u true ∧ u.status = .running ∧
        u.heap = [rowOf v roads] ∧ u.regs 0 = .vec 0 ∧ u.regs 1 = .num ((k + 1 : Nat) : Int) ∧
        u.regs 3 = .num 1 ∧ (∀ r, r ≠ 1 → r ≠ 2 → u.regs r = s.regs r) ∧
        u.steps = s.steps + 4 := by
      refine ⟨_, BigK.seq (BigK.op _ _ ?_) (BigK.ite_eq_true (m := 1) (n := 1) ?_ ?_ rfl
        (BigK.seq (BigK.op _ _ ?_) (BigK.again _ ?_))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, hrd]
      intro r hr1 hr2; simp [hr1, hr2]
    obtain ⟨t, ht, ht1, ht2, ht3, ht4, hts⟩ := ih (k + 1) u (by omega) u1 u2 u3 u4 u5
    refine ⟨t, Big.fix_again hu ht, ht1, ht2, ht3, fun r hr1 hr2 => ?_, ?_⟩
    · rw [ht4 r hr1 hr2, u6 r hr1 hr2]
    · omega
/-! ## The whole program -/

/-- The seen towns when the sweeps start: only town 0. -/
theorem start_good {v : Nat} {roads : List Bool} (hv : 1 ≤ v) :
    ((List.replicate v false).set 0 true).length = v ∧
      ((List.replicate v false).set 0 true)[0]? = some true ∧
      Sound v roads ((List.replicate v false).set 0 true) ∧
      Progress v roads ((List.replicate v false).set 0 true) 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  refine ⟨by simp, by simp, ?_, Or.inr ?_⟩
  · intro j hj
    cases j with
    | zero => exact .here 0
    | succ j => simp [List.getElem?_replicate] at hj
  · simp [List.replicate_succ, ones]

/-- The reference program answers every map of `v` towns in at most
`8 v³ + 6 v² + 13 v + 25` steps. -/
theorem reference_spec (v : Nat) (roads : List Bool) (hv : 1 ≤ v) (hr : roads.length = v * v) :
    ∃ f, (run reference.code f (init v roads)).status = .halted ∧
      (run reference.code f (init v roads)).steps ≤ 8 * v * v * v + 6 * v * v + 13 * v + 25 ∧
      Correct v roads (run reference.code f (init v roads)) := by
  -- the definitions
  obtain ⟨s₁, hb₁, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ : ∃ u,
      Big (Stmt.block defs) (init v roads) u ∧ u.status = .running ∧ u.heap = [rowOf v roads] ∧
      u.regs 0 = .vec 0 ∧ u.regs 1 = .num 0 ∧ u.regs 3 = .num 1 ∧ u.regs 4 = .num 0 ∧
      u.regs 7 = .num 0 ∧ u.regs 8 = .num 0 ∧ u.regs 9 = .num 0 ∧ u.regs 10 = .num 0 ∧
      u.steps = 13 := by
    refine ⟨?t, ?big, ?rest⟩
    case big =>
      simp only [defs]
      repeat' first
        | exact Big.skip _
        | (apply Big.op
           simp [Op.instr, init, rowInit, State.init, rowRegs, exec, State.next, setReg])
        | apply Big.block_cons
    case rest =>
      simp [init, rowInit, State.init, rowRegs, exec, State.next, setReg]; rfl
  -- counting the towns
  obtain ⟨s₂, hb₂, k1, k2, k3, k4, k5⟩ := count_loop v roads v 0 s₁ (by omega) g1 g2 g3 (by simpa using g4) g5
  -- making `seen`, marking town 0, and `left` := v
  have hv0 : 0 < (List.replicate v false).length := by simp; omega
  have hv1 : 0 < v := by omega
  obtain ⟨s₃, hb₃, hs₃, hs₃t⟩ : ∃ u, Big (Stmt.block [.op (.mkvec 5 1), .op (.write 5 4 3),
      .op (.copy 6 1)]) s₂ u ∧ Is v roads ((List.replicate v false).set 0 true) v 0 0 0 0 u ∧
      u.steps = s₂.steps + 2 * v + 3 := by
    have e0 := k4 0 (by decide) (by decide)
    have e3 := k4 3 (by decide) (by decide)
    have e4 := k4 4 (by decide) (by decide)
    have e7 := k4 7 (by decide) (by decide)
    have e8 := k4 8 (by decide) (by decide)
    have e9 := k4 9 (by decide) (by decide)
    have e10 := k4 10 (by decide) (by decide)
    rw [g3] at e0; rw [g5] at e3; rw [g6] at e4; rw [g7] at e7; rw [g8] at e8; rw [g9] at e9
    rw [g10] at e10
    refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.block_cons (Big.op _ _ ?_)
      (Big.block_cons (Big.op _ _ ?_) (Big.skip _))), ?_, ?_⟩
    all_goals try simp [exec, State.next, State.cells?, setReg, k1, k2, k3, e0, e3, e4, hv0, hv1]
    constructor <;>
      simp [exec, State.next, State.cells?, setReg, k1, k2, k3, e0, e3, e4, e7, e8, e9, e10, hv0, hv1]
    omega
  obtain ⟨hl, h0, hsound, hp⟩ := start_good (roads := roads) hv
  -- the sweeps
  obtain ⟨s₄, sn, I, J, P, F, hb₄, hs₄, hl₄, hsound₄, hc₄, hs₄t⟩ :=
    sweeps_loop hr v 0 _ 0 0 0 0 s₃ (by omega) hs₃ hl h0 hsound hp
  -- the answer
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, sn[w]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs₄
  obtain ⟨s₅, hb₅, hs₅r, hs₅, hs₅t⟩ : ∃ u, Big (Stmt.block [.seq (.op (.copy 12 1)) (.op (.dec 12)),
      .op (.read 13 5 12)]) s₄ u ∧ u.regs 13 = .num (if c then 1 else 0) ∧ u.status = .running ∧
      u.steps = s₄.steps + 3 := by
    refine ⟨_, Big.block_cons (Big.seq (Big.op _ _ ?_) (Big.op _ _ ?_))
      (Big.block_cons (Big.op _ _ ?_) (Big.skip _)), ?_⟩
    all_goals simp [exec, State.next, State.cells?, setReg, h1, h2, h3, h4, h5, h6, h7, hc]
  have hb : Big reference.main (init (w + 1) roads) (exec (Op.copy 0 13).instr s₅) := by
    rw [reference_main]
    refine Big.seq ?_ (Big.op _ _ (by simp [exec, State.next, hs₅]))
    simp only [defs, body]
    exact Big.block_append (l₁ := defs) hb₁ (Big.block_cons hb₂ (Big.block_append (l₁ := [_, _, _])
      hb₃ (Big.block_cons hb₄ hb₅)))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hb rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have e : (exec (Op.copy 0 13).instr s₅).steps = s₅.steps + 1 := by simp [exec, State.next]
    have e2 := cube_expand (w + 1)
    omega
  · have hfr0 : (run reference.code f (init (w + 1) roads)).regs 0 =
        .num (if c then 1 else 0) := by
      rw [hfr]; simp [exec, State.next, setReg, hs₅r]
    rw [Correct, show w + 1 - 1 = w by omega]
    cases c
    · refine answers_of_false (fun hd => ?_) (by simpa using hfr0)
      have := hc₄ _ hd; rw [hc] at this; simp at this
    · exact answers_of_true (hsound₄ _ hc) (by simpa using hfr0)

end BetterBound.Problems.Reach
