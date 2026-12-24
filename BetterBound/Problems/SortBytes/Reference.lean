import BetterBound.Problems.SortBytes.Swaps

set_option linter.unusedSimpArgs false

/-!
# The reference program for `sort-bytes` and `sort-bytes-low-memory`

Bubble sort, written in Scheme. It goes along the list once for each byte, and
swaps every pair of neighbours that is out of order. Each pass carries the
largest byte not yet in place to the end of the list. It works in the input
vector and uses a few counters, so it also meets the memory limit of
`sort-bytes-low-memory`.

The proofs use `compare` and `swap` and their proofs from `Swaps.lean`, which
also says which register holds which variable.
-/

namespace BetterBound.Problems.SortBytes

open BetterBound BetterBound.Lang BetterBound.Scheme

attribute [-simp] Int.natCast_add Int.natCast_mul
attribute [local simp] Int.natCast_nonneg pull_add pull_add_one pull_add_eight pull_mul
  pull_eight_mul pull_sub_one pull_ite natCast_eq_one ite_eq_one ite_eq_zero
  pull_add_succ_sub_one

/-! ## The program -/

/-- The reference program: bubble sort, in place. -/
def reference : Scheme.Program := scheme! "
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
  ; one pass: go along the list and swap each pair of neighbours that is out
  ; of order, so the largest byte not yet in place moves to the end
  (define (bubble)
    (if (not (= after len))
        (begin
          (compare)
          (if (= bigger one)
              (swap)
              (begin
                (set! mover after)
                (set! after (+ after 8))))
          (bubble))))
  ; one pass for each byte
  (define (passes)
    (if (not (= next zero))
        (begin
          (set! next (- next 8))
          (set! mover zero)
          (set! after mover)
          (set! after (+ after 8))
          (bubble)
          (passes))))
  (set! next len)
  (passes)
  xs)"

/-! ## What it translates to -/

/-- `bubble`: one pass. -/
def bubble : Stmt := .fix (.ite (.ne 4 1) (Stmt.block [compare,
  .ite (.eq 6 5) swap (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]), .again]) .skip)

/-- The start of a pass: one pass fewer to go, and the first two bytes. -/
def startPass : List Stmt := [Stmt.rep 8 (.op (.dec 2)), .op (.copy 3 11), .op (.copy 4 3),
  Stmt.rep 8 (.op (.inc 4))]

/-- `passes`. -/
def passes : Stmt := .fix (.ite (.ne 2 11) (Stmt.block (startPass ++ [bubble, .again])) .skip)

/-- The program's eleven definitions. -/
def defs : List Stmt := [.op (.len 1 0), .op (.const 2 0), .op (.const 3 0), .op (.const 4 0),
  .op (.const 5 1), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 0)]

theorem reference_main : reference.main = Stmt.block (defs ++ [.op (.copy 2 1), passes]) := by
  decide +kernel

/-! ## One pass, on lists

`carry c l` is what a pass does to `c :: l`: it carries the larger byte along,
leaving the smaller one behind at each step. -/

/-- A pass over `c :: l`. -/
def carry (c : List Bool) : List (List Bool) → List (List Bool)
  | [] => [c]
  | y :: r => if ofBits y < ofBits c then y :: carry c r else c :: carry y r

/-- A pass over a list. -/
def pass : List (List Bool) → List (List Bool)
  | [] => []
  | c :: r => carry c r

theorem carry_perm (c : List Bool) : ∀ l, (carry c l).Perm (c :: l)
  | [] => List.Perm.refl _
  | y :: r => by
    unfold carry
    split
    · exact ((carry_perm c r).cons y).trans (List.Perm.swap c y r)
    · exact (carry_perm y r).cons c

theorem pass_perm : ∀ l, (pass l).Perm l
  | [] => List.Perm.refl _
  | c :: r => carry_perm c r

/-- A pass ends with the largest byte it saw. -/
theorem carry_last (c : List Bool) : ∀ l, ∃ X m, carry c l = X ++ [m] ∧
    (∀ x ∈ X, ofBits x ≤ ofBits m) ∧ ofBits c ≤ ofBits m ∧ ∀ y ∈ l, ofBits y ≤ ofBits m
  | [] => ⟨[], c, rfl, by simp, Nat.le_refl _, by simp⟩
  | y :: r => by
    unfold carry
    split
    · obtain ⟨X, m, h, hX, hc, hr⟩ := carry_last c r
      refine ⟨y :: X, m, by rw [h]; rfl, ?_, hc, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hX x hx
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hr z hz
    · obtain ⟨X, m, h, hX, hc, hr⟩ := carry_last y r
      refine ⟨c :: X, m, by rw [h]; rfl, ?_, by omega, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hX x hx
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hc
        · exact hr z hz

/-- A pass changes nothing in a sorted list that starts no lower than `c`. -/
theorem carry_sorted (c : List Bool) : ∀ B, Sorted B → (∀ b ∈ B, ofBits c ≤ ofBits b) →
    carry c B = c :: B
  | [], _, _ => rfl
  | b :: B, hB, hc => by
    unfold Sorted at hB
    rw [List.pairwise_cons] at hB
    have hcb := hc b (by simp)
    rw [carry, if_neg (by omega), carry_sorted b B hB.2 hB.1]

/-- A pass over `l ++ B`, where `B` is sorted and nothing before it is larger. -/
theorem carry_append (B : List (List Bool)) (hB : Sorted B) : ∀ (l : List (List Bool)) c,
    (∀ a ∈ c :: l, ∀ b ∈ B, ofBits a ≤ ofBits b) → carry c (l ++ B) = carry c l ++ B
  | [], c, h => by
    rw [List.nil_append, carry_sorted c B hB (h c (by simp))]; rfl
  | y :: l, c, h => by
    simp only [List.cons_append, carry]
    have hc : ∀ a ∈ c :: l, ∀ b ∈ B, ofBits a ≤ ofBits b := fun a ha =>
      h a (by rcases List.mem_cons.mp ha with rfl | ha <;> simp [*])
    have hy : ∀ a ∈ y :: l, ∀ b ∈ B, ofBits a ≤ ofBits b := fun a ha =>
      h a (by rcases List.mem_cons.mp ha with rfl | ha <;> simp [*])
    split
    · rw [carry_append B hB l c hc]; rfl
    · rw [carry_append B hB l y hy]; rfl

/-- `k` passes. -/
def passesL : Nat → List (List Bool) → List (List Bool)
  | 0, l => l
  | k + 1, l => passesL k (pass l)

/-- After `k` passes the last `k` bytes are the largest, in order. -/
theorem passesL_split : ∀ (k : Nat) (A B : List (List Bool)), k ≤ A.length → Sorted B →
    (∀ a ∈ A, ∀ b ∈ B, ofBits a ≤ ofBits b) →
    ∃ A' B', passesL k (A ++ B) = A' ++ B' ∧ A'.length + k = A.length ∧ Sorted B' ∧
      (A' ++ B').Perm (A ++ B)
  | 0, A, B, _, hB, _ => ⟨A, B, rfl, by simp, hB, List.Perm.refl _⟩
  | k + 1, A, B, hk, hB, hAB => by
    obtain ⟨a, A₁, rfl⟩ : ∃ a A₁, A = a :: A₁ := by
      cases A with
      | nil => simp at hk
      | cons a A₁ => exact ⟨a, A₁, rfl⟩
    obtain ⟨X, m, hX, hXm, ham, hA₁m⟩ := carry_last a A₁
    have hp : pass (a :: A₁ ++ B) = X ++ (m :: B) := by
      simp only [List.cons_append, pass]
      rw [carry_append B hB A₁ a hAB, hX]; simp
    have hpX : (X ++ [m]).Perm (a :: A₁) := hX ▸ carry_perm a A₁
    have hmem : ∀ x ∈ X ++ [m], x ∈ a :: A₁ := fun x hx => hpX.subset hx
    have hlen : X.length + 1 = A₁.length + 1 := by simpa using hpX.length_eq
    have hmB : ∀ b ∈ B, ofBits m ≤ ofBits b := fun b hb => hAB m (hmem m (by simp)) b hb
    have hB' : Sorted (m :: B) := by
      unfold Sorted at hB ⊢; exact List.pairwise_cons.mpr ⟨hmB, hB⟩
    have hXB : ∀ x ∈ X, ∀ b ∈ m :: B, ofBits x ≤ ofBits b := by
      intro x hx b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hXm x hx
      · exact hAB x (hmem x (by simp [hx])) b hb
    obtain ⟨A', B', h, hl, hs, hperm⟩ := passesL_split k X (m :: B) (by simp at hk; omega) hB' hXB
    refine ⟨A', B', by rw [passesL, hp, h], by simp; omega, hs, hperm.trans ?_⟩
    have : (X ++ m :: B).Perm (X ++ [m] ++ B) := by simp
    exact this.trans (hpX.append_right B)

/-- `n` passes sort a list of `n` bytes. -/
theorem passesL_sorted (U : List (List Bool)) :
    Sorted (passesL U.length U) ∧ (passesL U.length U).Perm U := by
  obtain ⟨A', B', h, hl, hs, hp⟩ := passesL_split U.length U [] (Nat.le_refl _) (by simp [Sorted])
    (by simp)
  have hA : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hA
  rw [List.append_nil] at h
  simp only [List.nil_append, List.append_nil] at hs hp
  rw [h]; exact ⟨hs, hp⟩

theorem length_pass (l : List (List Bool)) : (pass l).length = l.length := (pass_perm l).length_eq

theorem bytes_pass {l : List (List Bool)} (h : Bytes l) : Bytes (pass l) :=
  Bytes.of_perm (pass_perm l) h

/-! ## One pass, on the machine -/

theorem advance_spec {L I J K GT : Nat} {cells : List Bool} (s : State)
    (hs : Is L I J K GT cells s) (hKL : K + 8 ≤ L) :
    ∃ t, Big (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]) s t ∧
      Is L I K (K + 8) GT cells t ∧ t.steps = s.steps + 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
    ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => big_auto
  case is => constructor <;> simp_all [exec, State.next, State.cells?, setReg] <;> (try omega) <;>
    try wide_auto
  case st => simp_all [exec, State.next, State.cells?, setReg]

theorem bubble_loop {L I : Nat} :
    ∀ (R D : List (List Bool)) (c : List Bool) (J K GT : Nat) (s : State),
      Bytes D → Bytes R → c.length = 8 → J = 8 * D.length → K = J + 8 →
      L = 8 * (D.length + 1 + R.length) → Is L I J K GT (D ++ c :: R).flatten s →
      ∃ t J' K' GT', Big bubble s t ∧ Is L I J' K' GT' (D ++ carry c R).flatten t ∧
        t.steps ≤ s.steps + 155 * R.length + 1 := by
  intro R
  induction R with
  | nil =>
    intro D c J K GT s _ _ _ hJ hK hL hs
    refine ⟨Lang.tick s 1, J, K, GT,
      Big.fix_done (Big.ite_ne_false hs.r4 hs.r1 (by simp at hL; omega) (Big.skip _)), ?_, by simp⟩
    simpa [carry] using hs.tick 1
  | cons y R' ih =>
    intro D c J K GT s hD hR hc hJ hK hL hs
    have hy : y.length = 8 := hR y (by simp)
    have hR' : Bytes R' := fun b hb => hR b (by simp [hb])
    have hKL : K + 8 ≤ L := by simp at hL; omega
    have hne : (K : Int) ≠ (L : Int) := by omega
    obtain ⟨u, hu, hu1, hus⟩ := cmp_spec hD hc hy hJ hK _ (hs.tick 1)
    by_cases hyc : ofBits y < ofBits c
    · -- swap, and carry `c` on
      simp only [hyc, ite_true] at hu1
      obtain ⟨w, hw, hw1, hws⟩ := swap_spec hD hR' hc hy hJ hK hKL _ (hu1.tick 1)
      have hite : Big (Stmt.ite (.eq 6 5) swap
          (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))])) u w :=
        Big.ite_eq_true hu1.r6 hu1.r5 rfl hw
      have hbody : BigK (Stmt.ite (.ne 4 1) (Stmt.block [compare,
          .ite (.eq 6 5) swap (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]),
          .again]) .skip) s (Lang.tick w 1) true :=
        BigK.ite_ne_true hs.r4 hs.r1 hne
          (BigK.block_snoc (l := [_, _]) (Big.block_cons hu (Big.block_cons hite (Big.skip _)))
            (BigK.again _ hw1.status))
      have hcells : (D ++ y :: c :: R').flatten = ((D ++ [y]) ++ c :: R').flatten := by simp
      rw [hcells] at hw1
      obtain ⟨t, J', K', GT', ht, ht1, hts⟩ := ih (D ++ [y]) c K (K + 8) 1 (Lang.tick w 1)
        (hD.append (Bytes.cons hy (fun _ h => by simp at h))) hR' hc (by simp; omega) rfl
        (by simp at hL ⊢; omega) (hw1.tick 1)
      refine ⟨t, J', K', GT', Big.fix_again hbody ht, ?_, ?_⟩
      · simpa [carry, hyc] using ht1
      · simp at hts hws hus ⊢; omega
    · -- leave `c` behind, and carry `y` on
      simp only [hyc, ite_false] at hu1
      obtain ⟨v, hv, hv1, hvs⟩ := advance_spec _ (hu1.tick 1) hKL
      have hite : Big (Stmt.ite (.eq 6 5) swap
          (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))])) u (Lang.tick v 1) :=
        Big.ite_eq_false hu1.r6 hu1.r5 (by simp) hv
      have hbody : BigK (Stmt.ite (.ne 4 1) (Stmt.block [compare,
          .ite (.eq 6 5) swap (Stmt.block [.op (.copy 3 4), Stmt.rep 8 (.op (.inc 4))]),
          .again]) .skip) s (Lang.tick (Lang.tick v 1) 1) true :=
        BigK.ite_ne_true hs.r4 hs.r1 hne
          (BigK.block_snoc (l := [_, _]) (Big.block_cons hu (Big.block_cons hite (Big.skip _)))
            (BigK.again _ (by simpa using hv1.status)))
      have hcells : (D ++ c :: y :: R').flatten = ((D ++ [c]) ++ y :: R').flatten := by simp
      rw [hcells] at hv1
      obtain ⟨t, J', K', GT', ht, ht1, hts⟩ := ih (D ++ [c]) y K (K + 8) 0
        (Lang.tick (Lang.tick v 1) 1) (hD.append (Bytes.cons hc (fun _ h => by simp at h))) hR' hy
        (by simp; omega) rfl (by simp at hL ⊢; omega) ((hv1.tick 1).tick 1)
      refine ⟨t, J', K', GT', Big.fix_again hbody ht, ?_, ?_⟩
      · simpa [carry, hyc] using ht1
      · simp at hts hvs hus ⊢; omega

/-! ## All the passes -/

theorem startPass_spec {L I J K GT : Nat} {cells : List Bool} (s : State)
    (hs : Is L I J K GT cells s) (hI : 8 ≤ I) :
    ∃ t, Big (Stmt.block startPass) s t ∧ Is L (I - 8) 0 8 GT cells t ∧
      t.steps = s.steps + 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨v7, h10⟩, ⟨v8, h11⟩, ⟨v9, h12⟩,
    ⟨v10, h13⟩, h14, hm, hw, hbI, hbJ, hbK⟩ := hs
  refine ⟨?t, ?big, ?is, ?st⟩
  case big => simp only [startPass]; big_auto
  case is => constructor <;> (try simp_all [exec, State.next, State.cells?, setReg]) <;>
    (try omega) <;> try wide_auto
  case st => simp_all [exec, State.next, State.cells?, setReg]

theorem passes_loop {n : Nat} :
    ∀ (i : Nat) (U : List (List Bool)) (s : State) (J K GT : Nat), i ≤ n → Bytes U →
      U.length = n → Is (8 * n) (8 * i) J K GT U.flatten s →
      ∃ t J' K' GT', Big passes s t ∧ Is (8 * n) 0 J' K' GT' (passesL i U).flatten t ∧
        t.steps ≤ s.steps + i * (155 * n) + 1 := by
  intro i
  induction i with
  | zero =>
    intro U s J K GT _ _ _ hs
    exact ⟨Lang.tick s 1, J, K, GT, Big.fix_done (Big.ite_ne_false hs.r2 hs.r11 rfl (Big.skip _)),
      by simpa [passesL] using hs.tick 1, by simp⟩
  | succ i ih =>
    intro U s J K GT hi hU hn hs
    obtain ⟨c, R, rfl⟩ : ∃ c R, U = c :: R := by
      cases U with
      | nil => simp at hn; omega
      | cons c R => exact ⟨c, R, rfl⟩
    have hc : c.length = 8 := hU c (by simp)
    have hR : Bytes R := fun b hb => hU b (by simp [hb])
    have hne : ((8 * (i + 1) : Nat) : Int) ≠ 0 := by omega
    obtain ⟨u, hu, hu1, hus⟩ := startPass_spec _ (hs.tick 1) (by omega)
    rw [show 8 * (i + 1) - 8 = 8 * i by omega] at hu1
    obtain ⟨v, J', K', GT', hv, hv1, hvs⟩ := bubble_loop (L := 8 * n) (I := 8 * i) R [] c 0 8 GT u (fun _ h => by simp at h)
      hR hc (by simp) rfl (by simp at hn ⊢; omega) (by simpa using hu1)
    have hbody : BigK (Stmt.ite (.ne 2 11) (Stmt.block (startPass ++ [bubble, .again])) .skip) s
        (Lang.tick v 1) true :=
      BigK.ite_ne_true hs.r2 hs.r11 hne
        (BigK.block_snoc (l := startPass ++ [bubble])
          (Big.block_append hu (Big.block_cons hv (Big.skip _))) (BigK.again _ hv1.status))
    have hv1' : Is (8 * n) (8 * i) J' K' GT' (pass (c :: R)).flatten v := by simpa [pass] using hv1
    obtain ⟨t, J'', K'', GT'', ht, ht1, hts⟩ := ih (pass (c :: R)) (Lang.tick v 1) J' K' GT'
      (by omega) (bytes_pass hU) (by rw [length_pass]; exact hn) (hv1'.tick 1)
    refine ⟨t, J'', K'', GT'', Big.fix_again hbody ht, by simpa [passesL] using ht1, ?_⟩
    simp at hts hvs hus hn ⊢
    rw [Nat.succ_mul]
    have : 155 * R.length + 22 ≤ 155 * n := by omega
    omega

/-- The program's run on `x`, up to its last statement: it sorts `x` in the
input vector, makes no vector, and keeps every number at most `8 n + 8`. -/
theorem body_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ t S J K GT, Big reference.main (init x) t ∧ S.Perm x ∧ Sorted S ∧
      Is (8 * x.length) 0 J K GT S.flatten t ∧ t.steps ≤ x.length * (155 * x.length) + 13 := by
  have hlen := length_flatten_bytes hx
  obtain ⟨u, hu, hu1, hus⟩ : ∃ u, Big (Stmt.block (defs ++ [.op (.copy 2 1)])) (init x) u ∧
      Is (8 * x.length) (8 * x.length) 0 0 0 x.flatten u ∧ u.steps = 12 := by
    simp only [defs, List.cons_append, List.nil_append]
    refine ⟨?t, ?big, ?is, ?st⟩
    case big =>
      repeat' first
        | exact Big.skip _
        | (apply Big.op
           simp [Op.instr, init, State.init, initRegs, exec, State.next, State.cells?, setReg])
        | apply Big.block_cons
    case is =>
      constructor <;> simp [*, init, State.init, initRegs, exec, State.next, State.cells?, setReg]
        <;> try wide_auto
    case st => simp [init, State.init, initRegs, exec, State.next, State.cells?, setReg]
  obtain ⟨t, J, K, GT, ht, ht1, hts⟩ :=
    passes_loop (n := x.length) x.length x u 0 0 0 (Nat.le_refl _) hx rfl hu1
  obtain ⟨hs, hp⟩ := passesL_sorted x
  refine ⟨t, passesL x.length x, J, K, GT, ?_, hp, hs, ht1, by omega⟩
  rw [reference_main, show defs ++ [.op (.copy 2 1), passes] =
    (defs ++ [.op (.copy 2 1)]) ++ [passes] by simp]
  exact Big.block_append hu (Big.block_cons ht (Big.skip _))

theorem digits_eight_mul_add (n : Nat) :
    (toBits (8 * n + 8)).length ≤ 4 * digitsPlusOne n := by
  have h := lt_two_pow_toBits_length n
  have h2 : 8 * n + 8 < 2 ^ ((toBits n).length + 4) := by
    rw [Nat.pow_add]; omega
  have := toBits_length_le_iff.mpr h2
  unfold digitsPlusOne; omega

/-- The reference program sorts every list of n bytes in at most
`155 n² + 14` steps, in the input vector, with extra memory at most four times
the number of digits of n, plus one. -/
theorem reference_spec (x : List (List Bool)) (hx : Bytes x) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤ 155 * x.length * x.length + 0 * x.length + 14 ∧
      Correct x (run reference.code f (init x)) ∧
      (run reference.code f (init x)).memory ≤ 4 * digitsPlusOne x.length := by
  obtain ⟨t, S, J, K, GT, ht, hSp, hSs, ht1, hts⟩ := body_spec x hx
  obtain ⟨f, hf, hfs, hfr, hfh, hfm, hfw⟩ := Program.run ht rfl rfl
  refine ⟨f, hf, ?_, ⟨0, S, by rw [hfr, ht1.r0], by rw [hfh, ht1.heap]; rfl, hSp, hSs⟩, ?_⟩
  · rw [hfs]
    have : x.length * (155 * x.length) = 155 * x.length * x.length := by
      rw [Nat.mul_comm x.length (155 * x.length)]
    omega
  · unfold State.memory
    rw [hfm, hfw, ht1.made]
    exact Nat.le_trans (by simpa using ht1.wide) (digits_eight_mul_add x.length)

end BetterBound.Problems.SortBytes
