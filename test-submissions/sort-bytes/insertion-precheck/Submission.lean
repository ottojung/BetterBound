import BetterBound.Problems.SortBytesLowMemory

/-! Insertion sort, in the input vector.

It inserts the bytes into the sorted end of the list one at a time, from the
last byte to the first. A byte moves right past each smaller neighbour, by
comparing the two bytes from the top bit down and swapping their bits, and stops
at the first neighbour that is not smaller. So inserting into a sorted part of
m bytes costs at most 155 m + 100 steps, and the whole list of n bytes at most
78 n² + 23 n + 14: about half of what bubble sort takes, because the sorted part
grows from nothing.

It uses `compare` and `swap` and their proofs from the library
(`BetterBound.Problems.SortBytes.Swaps`). It makes no vector and keeps every
number at most `8 n + 8`, so it also meets the memory limit of
`sort-bytes-low-memory`. -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

open BetterBound BetterBound.Lang BetterBound.Scheme BetterBound.Problems BetterBound.Problems.SortBytes

namespace BetterBoundSubmission

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [-simp] Nat.cast_ite
attribute [local simp] Int.natCast_nonneg
  BetterBound.Problems.SortBytes.pull_add BetterBound.Problems.SortBytes.pull_add_one
  BetterBound.Problems.SortBytes.pull_add_eight BetterBound.Problems.SortBytes.pull_mul
  BetterBound.Problems.SortBytes.pull_eight_mul BetterBound.Problems.SortBytes.pull_sub_one
  BetterBound.Problems.SortBytes.pull_ite BetterBound.Problems.SortBytes.natCast_eq_one
  BetterBound.Problems.SortBytes.ite_eq_one BetterBound.Problems.SortBytes.ite_eq_zero
  BetterBound.Problems.SortBytes.pull_add_succ_sub_one

/-- Insertion sort, in place. -/
def program : Scheme.Program := scheme! "
(define (sort-bytes xs)
  (define len (vector-length xs))
  (define next 0)
  (define mover 0)
  (define after 0)
  (define one 1)
  (define bigger 0)
  (define i 0)
  (define j 0)
  (define bit-a 0)
  (define bit-b 0)
  (define zero 0)
  ; bigger := 1 if the byte at mover is larger than the byte at after: compare
  ; the bits from the top down, and stop at the first bit where they differ
  (define (compare-loop)
    (if (not (= i mover))
        (begin
          (set! i (- i 1))
          (set! j (- j 1))
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (if (= bit-a bit-b)
              (compare-loop)
              (set! bigger bit-a)))))
  (define (compare)
    (set! i after)
    (set! j after)
    (set! j (+ j 8))
    (set! bigger 0)
    (compare-loop))
  ; exchange the bytes at mover and after, then move both one byte on
  (define (swap-loop)
    (if (not (= i after))
        (begin
          (set! bit-a (vector-ref xs i))
          (set! bit-b (vector-ref xs j))
          (vector-set! xs i bit-b)
          (vector-set! xs j bit-a)
          (set! i (+ i 1))
          (set! j (+ j 1))
          (swap-loop))))
  (define (swap)
    (set! i mover)
    (set! j after)
    (swap-loop)
    (set! mover after)
    (set! after (+ after 8)))
  ; move the byte right past each smaller neighbour
  (define (move-right)
    (if (not (= after len))
        (begin
          (compare)
          (if (= bigger one)
              (begin (swap) (move-right))))))
  ; insert the next byte, going from the end of the list towards its start
  (define (insert-next)
    (set! next (- next 8))
    (set! mover next)
    (set! after mover)
    (set! after (+ after 8))
    (move-right))
  (define (insert-all)
    (if (not (= next zero))
        (begin (insert-next) (insert-all))))
  (set! next len)
  (insert-all)
  xs)"

/-- `move-right`. -/
def moveRight : Stmt := .fix (.ite (.ne 4 1)
  (Stmt.block [compare, .ite (.eq 6 5) (Stmt.block [swap, .again]) .skip]) .skip)

/-- `insert-next`. -/
def insertNext : Stmt := Stmt.block [Stmt.rep 8 (.op (.dec 2)), .op (.copy 3 2), .op (.copy 4 3),
  Stmt.rep 8 (.op (.inc 4)), moveRight]

/-- `insert-all`. -/
def outer : Stmt := .fix (.ite (.ne 2 11) (Stmt.block [insertNext, .again]) .skip)

/-- The program's eleven definitions. -/
def vars : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 1), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0)]

theorem program_main : program.main = Stmt.block (vars ++ [.op (.copy 2 1), outer]) := by
  decide +kernel


theorem start_outer {L I J K GT : Nat} {cells : List Bool} {s : State}
    (h : Is L I J K GT cells s) (hI : 8 ≤ I) :
    ∃ t, Big (Stmt.block [Stmt.rep 8 (.op (.dec 2)), .op (.copy 3 2), .op (.copy 4 3),
      Stmt.rep 8 (.op (.inc 4))]) s t ∧ Is L (I - 8) (I - 8) (I - 8 + 8) GT cells t ∧
      t.steps = s.steps + 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
    ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := h
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => big_auto
  case is => constructor <;> (try simp_all [exec, State.next, State.cells?, setReg]) <;> (try omega) <;>
    try wide_auto
  case st => simp_all [exec, State.next, State.cells?, setReg]



theorem inner_loop {L I : Nat} {Pre : List (List Bool)} (hPre : Bytes Pre) :
    ∀ (B A : List (List Bool)) (v : List Bool) (J K GT : Nat) (s : State),
      Bytes A → Bytes B → v.length = 8 →
      Sorted (A ++ B) → (∀ a ∈ A, ofBits a < ofBits v) →
      J = 8 * (Pre.length + A.length) → K = J + 8 →
      L = 8 * (Pre.length + A.length + 1 + B.length) →
      Is L I J K GT (Pre ++ A ++ v :: B).flatten s →
      ∃ t S J' K' GT', Big moveRight s t ∧ S.Perm (A ++ v :: B) ∧ Sorted S ∧
        Is L I J' K' GT' (Pre ++ S).flatten t ∧ t.steps ≤ s.steps + 155 * B.length + 80 := by
  intro B
  induction B with
  | nil =>
    intro A v J K GT s hA _ hv hAB hlt hJ hK hL hs
    refine ⟨_, A ++ v :: [], J, K, GT,
      Big.fix_done (Big.ite_ne_false hs.r4 hs.r1 (by simp at hL; omega) (Big.skip _)),
      List.Perm.refl _, sorted_insert_stop (by simpa using hAB) hlt (by simp), ?_, ?_⟩
    · simpa [List.append_assoc] using hs.tick 1
    · simp
  | cons Y B' ih =>
    intro A v J K GT s hA hB hv hAB hlt hJ hK hL hs
    have hY : Y.length = 8 := hB Y (by simp)
    have hB' : Bytes B' := fun b hb => hB b (by simp [hb])
    have hPA : Bytes (Pre ++ A) := hPre.append hA
    have hcells : (Pre ++ A ++ v :: Y :: B').flatten = ((Pre ++ A) ++ v :: Y :: B').flatten := by
      rw [List.append_assoc]
    rw [hcells] at hs
    have hKL : (K : Int) ≠ (L : Int) := by simp at hL; omega
    obtain ⟨c, hc, hc1, hcs⟩ := cmp_spec hPA hv hY (by simp; omega) hK _ (hs.tick 1)
    by_cases hYv : ofBits Y < ofBits v
    · -- swap and go on
      simp only [hYv, ite_true] at hc1
      obtain ⟨w, hw, hw1, hws⟩ := swap_spec hPA hB' hv hY (by simp; omega) hK (by simp at hL; omega) _ (hc1.tick 1)
      have hsw : BigK (Stmt.ite (.eq 6 5) (Stmt.block [swap, .again]) .skip) c (Lang.tick w 1)
          true :=
        BigK.ite_eq_true hc1.r6 hc1.r5 rfl (BigK.block_snoc (l := [swap]) hw
          (BigK.again _ hw1.status))
      have hbody : BigK (Stmt.ite (.ne 4 1) (Stmt.block [compare,
          .ite (.eq 6 5) (Stmt.block [swap, .again]) .skip]) .skip) s (Lang.tick w 1) true :=
        BigK.ite_ne_true hs.r4 hs.r1 hKL (BigK.block_snoc (l := [compare]) hc hsw)
      have hcells' : ((Pre ++ A) ++ Y :: v :: B').flatten = (Pre ++ (A ++ [Y]) ++ v :: B').flatten := by
        simp
      rw [hcells'] at hw1
      obtain ⟨t, S, J', K', GT', ht, hSp, hSs, ht1, hts⟩ :=
        ih (A ++ [Y]) v K (K + 8) 1 (Lang.tick w 1)
          (hA.append (Bytes.cons hY (fun _ h => by simp at h))) hB' hv
          (by simpa using hAB)
          (by
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hlt a ha
            · simp at ha; subst ha; exact hYv)
          (by simp; omega) rfl (by simp at hL ⊢; omega) (hw1.tick 1)
      refine ⟨t, S, J', K', GT', Big.fix_again hbody ht, ?_, hSs, ht1, ?_⟩
      · refine hSp.trans ?_
        simp only [List.append_assoc, List.singleton_append]
        exact List.Perm.append_left A (List.Perm.swap v Y B')
      · simp at hts hws hcs ⊢; omega
    · -- stop here
      simp only [hYv, ite_false] at hc1
      have hno := BigK.ite_eq_false (t := Stmt.block [swap, .again]) hc1.r6 hc1.r5
        (by simp) (Big.skip (Lang.tick c 1))
      have hbody := BigK.ite_ne_true (e := Stmt.skip) hs.r4 hs.r1 hKL
        (BigK.block_snoc (l := [compare]) hc hno)
      refine ⟨_, A ++ v :: Y :: B', J, K, 0, Big.fix_done hbody,
        List.Perm.refl _, sorted_insert_stop hAB hlt (by simpa using hYv), ?_, ?_⟩
      · have := ((hc1.tick 1).tick 1).tick 1
        simpa [List.append_assoc] using this
      · simp at hcs ⊢; omega

theorem outer_loop (x : List (List Bool)) (hx : Bytes x) :
    ∀ i (S : List (List Bool)) (s : State) (J K GT : Nat), i ≤ x.length →
      S.Perm (x.drop i) → Sorted S →
      Is (8 * x.length) (8 * i) J K GT (x.take i ++ S).flatten s →
      ∃ t S' J' K' GT', Big outer s t ∧ S'.Perm x ∧ Sorted S' ∧
        Is (8 * x.length) 0 J' K' GT' S'.flatten t ∧
        2 * t.steps + 155 * (i * (i + 1)) ≤ 2 * s.steps + i * (310 * x.length + 200) + 2 := by
  intro i
  induction i with
  | zero =>
    intro S s J K GT _ hp hS hs
    refine ⟨Lang.tick s 1, S, J, K, GT,
      Big.fix_done (Big.ite_ne_false hs.r2 hs.r11 rfl (Big.skip _)),
      by simpa using hp, hS, by simpa using hs.tick 1, by simp; omega⟩
  | succ i ih =>
    intro S s J K GT hi hp hS hs
    have hix : i < x.length := by omega
    have hlen : S.length = x.length - (i + 1) := by rw [hp.length_eq]; simp
    have hSb : Bytes S := Bytes.of_perm hp (fun b hb => hx b (List.mem_of_mem_drop hb))
    have hTb : Bytes (x.take i) := fun b hb => hx b (List.mem_of_mem_take hb)
    have hv : x[i].length = 8 := hx _ (List.getElem_mem hix)
    obtain ⟨u, hu, hu1, hus⟩ := start_outer (hs.tick 1) (by omega)
    have hcells : (x.take (i + 1) ++ S).flatten = (x.take i ++ [] ++ x[i] :: S).flatten := by
      have htk : x.take (i + 1) = x.take i ++ [x[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hix]; rfl
      rw [htk]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [hcells, show 8 * (i + 1) - 8 = 8 * i by omega] at hu1
    obtain ⟨t, S', J', K', GT', ht, hSp, hSs, ht1, hts⟩ :=
      inner_loop hTb S [] x[i] (8 * i) (8 * i + 8) GT u (fun _ h => by simp at h) hSb hv
        (by simpa using hS) (by simp) (by simp; omega) rfl (by simp; omega) hu1
    have hp' : S'.Perm (x.drop i) := by
      rw [List.drop_eq_getElem_cons hix]
      exact hSp.trans (List.Perm.cons _ hp)
    obtain ⟨w, S'', J'', K'', GT'', hw, hSp', hSs', hw1, hws⟩ :=
      ih S' (Lang.tick t 1) J' K' GT' (by omega) hp' hSs (ht1.tick 1)
    have hins : Big insertNext (Lang.tick s 1) t :=
      Big.block_append hu (Big.block_cons ht (Big.skip _))
    have hbody : BigK (Stmt.ite (.ne 2 11) (Stmt.block [insertNext, .again]) .skip) s
        (Lang.tick t 1) true :=
      BigK.ite_ne_true hs.r2 hs.r11 (by omega)
        (BigK.block_snoc (l := [insertNext]) hins (BigK.again _ ht1.status))
    refine ⟨w, S'', J'', K'', GT'', Big.fix_again hbody hw, hSp', hSs', hw1, ?_⟩
    simp at hus hws hts
    have e1 : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    have e2 : (i + 1) * (310 * x.length + 200) = i * (310 * x.length + 200) + (310 * x.length + 200) :=
      Nat.succ_mul _ _
    have e3 : 155 * S.length + 155 * (i + 1) = 155 * x.length := by omega
    omega

/-- The definitions and `(set! next len)`, from any state shaped like the start of a
run. It is stated for such a state, rather than for `init x` itself, so that
`simp` works with the facts about it and does not unfold the start state. -/
theorem setup_spec (x : List (List Bool)) (hx : Bytes x) (s : State)
    (h0 : s.regs 0 = .vec 0) (hr : ∀ r, r ≠ 0 → s.regs r = .num 0)
    (hh : s.heap = [x.flatten]) (hst : s.status = .running) (hsteps : s.steps = 0)
    (hm : s.made = 0) (hw : s.widest = 0) :
    ∃ u, Big (Stmt.block (vars ++ [.op (.copy 2 1)])) s u ∧
      Is (8 * x.length) (8 * x.length) 0 0 0 x.flatten u ∧ u.steps = 12 := by
  have hlen := length_flatten_bytes hx
  simp only [vars, List.cons_append, List.nil_append]
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => big_auto'
  case is =>
    constructor <;> simp [h0, hr, hh, hst, hsteps, hm, hw, hlen, exec, State.next, State.cells?,
      setReg] <;> try wide_auto
  case st => simp [h0, hr, hh, hst, hsteps, hm, hw, hlen, exec, State.next, State.cells?, setReg]

theorem init_regs (x : List (List Bool)) : ∀ r, r ≠ 0 → (init x).regs r = .num 0 := by
  intro r h
  simp only [init, State.init, initRegs, if_neg h]

theorem body_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ t S J K GT, Big program.main (init x) t ∧ S.Perm x ∧ Sorted S ∧
      Is (8 * x.length) 0 J K GT S.flatten t ∧
      2 * t.steps + 155 * (x.length * (x.length + 1)) ≤ x.length * (310 * x.length + 200) + 26 := by
  have hlen := length_flatten_bytes hx
  obtain ⟨u, hu, hu1, hus⟩ := setup_spec x hx (init x) rfl (init_regs x) rfl rfl rfl rfl rfl
  rw [show x.flatten = (x.take x.length ++ []).flatten by simp] at hu1
  obtain ⟨t, S, J, K, GT, ht, hSp, hSs, ht1, hts⟩ :=
    outer_loop x hx x.length [] u 0 0 0 (Nat.le_refl _) (by simp) (by simp [Sorted]) hu1
  refine ⟨t, S, J, K, GT, ?_, hSp, hSs, ht1, by omega⟩
  rw [program_main, show vars ++ [.op (.copy 2 1), outer] = (vars ++ [.op (.copy 2 1)]) ++ [outer]
    by simp]
  exact Big.block_append hu (Big.block_cons ht (Big.skip _))

/-- Insertion sort sorts every list of n bytes in at most `78 n² + 23 n + 14`
steps, in the input vector, with extra memory at most four times the number of
digits of n, plus one. -/
theorem program_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run program.code f (init x)).status = .halted ∧
      (run program.code f (init x)).steps ≤ 78 * x.length * x.length + 23 * x.length + 14 ∧
      Correct x (run program.code f (init x)) ∧
      (run program.code f (init x)).memory ≤ 4 * digitsPlusOne x.length := by
  obtain ⟨t, S, J, K, GT, ht, hSp, hSs, ht1, hts⟩ := body_spec x hx
  obtain ⟨f, hf, hfs, hfr, hfh, hfm, hfw⟩ := Program.run ht rfl rfl
  refine ⟨f, hf, ?_, ⟨0, S, by rw [hfr, ht1.r0], by rw [hfh, ht1.heap]; rfl, hSp, hSs⟩, ?_⟩
  · rw [hfs]
    have e1 : x.length * (x.length + 1) = x.length * x.length + x.length := Nat.mul_succ _ _
    have e2 : x.length * (310 * x.length + 200) = 310 * (x.length * x.length) + 200 * x.length := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm x.length 200]
    have e3 : 78 * x.length * x.length = 78 * (x.length * x.length) := Nat.mul_assoc _ _ _
    omega
  · unfold State.memory
    rw [hfm, hfw, ht1.made]
    exact Nat.le_trans (by simpa using ht1.wide) (digits_eight_mul_add x.length)

/-- Certified with the memory limit, and so for `sort-bytes` too. -/
theorem certificate : Certified problem program 156101014 1 :=
  (SortBytesLowMemory.certify_of_quadratic program 78 23 14 4 (by decide +kernel)
    (by decide +kernel) program_spec |> SortBytesLowMemory.Certified.toSortBytes

end BetterBoundSubmission
