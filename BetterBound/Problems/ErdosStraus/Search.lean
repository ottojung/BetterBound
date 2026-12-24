import BetterBound.Problems.ErdosStraus.Bounds
import BetterBound.Problems.Prime.Count

set_option linter.unusedSimpArgs false

/-!
# The search of the reference program for `erdos-straus`

The first part of the reference program (`Reference.lean`): a plain brute-force
search, done with nothing but adding and taking away 1. For every a from n down
to 1, and every b from 2n² down to 1, it works out `num = n·a·b` and
`den = 4ab - na - nb` by counting (multiplying is adding over and over), and then
tests whether `den` is at least 1 and divides `num`: it counts `num` down to 0,
with a second counter that counts down from `den` and starts again at `den`
whenever it reaches 0. That counter is back at `den` at the end exactly when
`den` divides `num`; when `den` is 0 or less the counter only goes down and never
comes back. When a pair passes, the program writes down a, b, `num` and `den`
in `fa`, `fb`, `fnum` and `fden`. It always tries every pair, so at the end these
hold the last good pair it found, or `fa` is still 0 when there is none. Why the
bounds 1 ≤ a ≤ n and 1 ≤ b ≤ 2n² are enough is in `Bounds.lean`. This file uses
only Lean's core library.

The registers are those of the program: 0 `n`, the input; 1 `zero`; 2 `a`; 3 `b`;
4 `bmax`, which is 2n²; 5 `i`, 6 `j` and 7 `k`, counters of the counting loops;
8 `num`; 9 `den`; 10 `left` and 11 `count`, the counters of the divisibility
test; 12 `fa`, 13 `fb`, 14 `fnum` and 15 `fden`, the good pair found. The
divisibility test is `countDown` from `Prime/Count.lean`.
-/

namespace BetterBound.Problems.ErdosStraus

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## General facts about loops

Nothing here is about this program: a rule for loops that count a register down
to 0, and the operations that add or take away 1. -/

/-- The loop `(define (f) (if (not (= k z)) (begin body ... (f))))`. -/
def loop (k z : Reg) (body : List Stmt) : Stmt :=
  .fix (.ite (.ne k z) (Stmt.block (body ++ [.again])) .skip)

/-- A loop on a counter `k` that goes down by one each round, with an invariant
`P i` for when `i` rounds are left. If each round costs at most `c` steps besides
the jump back to the top, the loop costs at most `i (c + 1) + 1`. -/
theorem loop_spec {k z : Reg} {body : List Stmt} (P : Nat → State → Prop) (c : Nat)
    (hP : ∀ i s, P i s → s.status = .running ∧ s.regs k = .num (i : Int) ∧ s.regs z = .num 0)
    (htick : ∀ i s, P i s → P i (tick s 1))
    (hbody : ∀ i s, P (i + 1) s →
      ∃ t, Big (Stmt.block body) (tick s 1) t ∧ P i t ∧ t.steps ≤ s.steps + c) :
    ∀ i s, P i s → ∃ t, Big (loop k z body) s t ∧ P 0 t ∧ t.steps ≤ s.steps + i * (c + 1) + 1 := by
  intro i
  induction i with
  | zero =>
    intro s hs
    obtain ⟨_, hk, hz⟩ := hP 0 s hs
    exact ⟨_, Big.fix_done (Big.ite_ne_false hk hz rfl (Big.skip _)), htick 0 s hs, by simp⟩
  | succ i ih =>
    intro s hs
    obtain ⟨hrun, hk, hz⟩ := hP (i + 1) s hs
    obtain ⟨t, ht, hPt, hts⟩ := hbody i s hs
    have hrt := (hP i t hPt).1
    have h1 : BigK (Stmt.block (body ++ [.again])) (tick s 1) (tick t 1) true :=
      BigK.block_snoc ht (BigK.again t hrt)
    have h2 := BigK.ite_ne_true (e := Stmt.skip) hk hz (by omega) h1
    simp only [past_true] at h2
    obtain ⟨u, hu, hPu, hus⟩ := ih (tick t 1) (htick i t hPt)
    refine ⟨u, Big.fix_again h2 hu, hPu, ?_⟩
    simp only [tick_steps] at hus
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Only the registers in `l` changed from `s` to `t`. -/
def Frame (s t : State) (l : List Reg) : Prop := ∀ r, r ∉ l → t.regs r = s.regs r

theorem Frame.refl (s : State) (l : List Reg) : Frame s s l := fun _ _ => rfl

theorem Frame.trans {s u t : State} {l : List Reg} (h1 : Frame s u l) (h2 : Frame u t l) :
    Frame s t l := fun r hr => by rw [h2 r hr, h1 r hr]

theorem Frame.mono {s t : State} {l l' : List Reg} (h : Frame s t l) (hl : ∀ r, r ∈ l → r ∈ l') :
    Frame s t l' := fun r hr => h r (fun h' => hr (hl r h'))

/-- A counting loop `(if (not (= k zero)) (begin (set! k (- k 1)) ops ... (f)))`
whose `ops` add `δ` to register `x`, cost at most `m` steps, and change no
register outside `x :: W`. It runs `K` rounds, adds `K δ` to `x`, and costs at
most `K (m + 3) + 1` steps. -/
theorem countLoop_spec (k x : Reg) (W : List Reg) (ops : List Stmt) (δ : Int) (m : Nat)
    (s : State) (hkW : k ∉ x :: W) (h1W : 1 ∉ k :: x :: W)
    (hops : ∀ (u : State) (w : Int), Frame s u (k :: x :: W) → u.status = .running →
      u.regs x = .num w → ∃ t, Big (Stmt.block ops) u t ∧ t.status = .running ∧
        t.regs x = .num (w + δ) ∧ Frame u t (x :: W) ∧ t.steps ≤ u.steps + m)
    (K : Nat) (v : Int) (hs : s.status = .running) (hk : s.regs k = .num (K : Int))
    (hz : s.regs 1 = .num 0) (hx : s.regs x = .num v) :
    ∃ t, Big (loop k 1 (.op (.dec k) :: ops)) s t ∧ t.status = .running ∧
      t.regs k = .num 0 ∧ t.regs x = .num (v + K * δ) ∧ Frame s t (k :: x :: W) ∧
      t.steps ≤ s.steps + K * (m + 3) + 1 := by
  have hk1 : k ≠ 1 := fun h => h1W (by simp [h])
  have hx1 : x ≠ 1 := fun h => h1W (by simp [h])
  have hkx : k ≠ x := fun h => hkW (by simp [h])
  obtain ⟨t, ht, ⟨h1, h2, h3, h4, h5⟩, hts⟩ := loop_spec (k := k) (z := 1)
    (body := .op (.dec k) :: ops)
    (fun i u => u.status = .running ∧ u.regs k = .num (i : Int) ∧ u.regs 1 = .num 0 ∧
      u.regs x = .num (v + ((K : Int) - i) * δ) ∧ Frame s u (k :: x :: W)) (m + 2)
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun i u h => by simpa [Frame] using h)
    (by
      intro i u ⟨hu1, hu2, hu3, hu4, hu5⟩
      let u1 := exec (Op.dec k).instr (tick u 1)
      have hu1r : u1.status = .running := by simp [u1, exec, State.next, hu1, hu2]
      have hu1k : u1.regs k = .num (i : Int) := by
        simp [u1, exec, State.next, setReg, hu2]
      have hu1f : Frame u u1 [k] := by
        intro r hr; simp at hr; simp [u1, exec, State.next, setReg, hu2, hr]
      have hu1x : u1.regs x = .num (v + ((K : Int) - (i + 1 : Nat)) * δ) := by
        rw [hu1f x (by simp [Ne.symm hkx]), hu4]
      obtain ⟨t, ht, ht1, ht2, ht3, ht4⟩ := hops u1 _
        (Frame.trans hu5 (Frame.mono hu1f (by simp))) hu1r hu1x
      refine ⟨t, Big.block_cons (Big.op _ _ hu1r) ht, ⟨ht1, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [ht3 k hkW, hu1k]
      · rw [ht3 1 (fun h => h1W (List.mem_cons_of_mem _ h)), hu1f 1 (by simp [Ne.symm hk1]), hu3]
      · rw [ht2]; congr 1; push_cast; grind
      · exact Frame.trans (Frame.trans hu5 (Frame.mono hu1f (by simp)))
          (Frame.mono ht3 (fun r hr => List.mem_cons_of_mem _ hr))
      · have : u1.steps = u.steps + 2 := by simp [u1, exec, State.next, hu2]
        omega)
    K s ⟨hs, hk, hz, by simpa using hx, Frame.refl _ _⟩
  exact ⟨t, ht, h1, h2, by simpa using h4, h5, hts⟩

/-! ## Single operations -/

theorem incs_spec (x : Reg) : ∀ (c : Nat) (u : State) (w : Int), u.status = .running →
    u.regs x = .num w → ∃ t, Big (Stmt.block (List.replicate c (.op (.inc x)))) u t ∧
      t.status = .running ∧ t.regs x = .num (w + c) ∧ Frame u t [x] ∧ t.steps = u.steps + c := by
  intro c
  induction c with
  | zero => intro u w hu hx; exact ⟨u, Big.skip _, hu, by simpa using hx, Frame.refl _ _, rfl⟩
  | succ c ih =>
    intro u w hu hx
    let u1 := exec (Op.inc x).instr u
    have h1 : u1.status = .running := by simp [u1, exec, State.next, hx, hu]
    have h2 : u1.regs x = .num (w + 1) := by simp [u1, exec, State.next, setReg, hx]
    have h3 : Frame u u1 [x] := by
      intro r hr; simp at hr; simp [u1, exec, State.next, setReg, hx, hr]
    obtain ⟨t, ht, ht1, ht2, ht3, ht4⟩ := ih u1 _ h1 h2
    refine ⟨t, Big.block_cons (Big.op _ _ h1) ht, ht1, ?_, Frame.trans h3 ht3, ?_⟩
    · rw [ht2]; congr 1; omega
    · simp [ht4, u1, exec, State.next, hx]; omega

theorem dec_spec (x : Reg) (u : State) (w : Int) (hu : u.status = .running)
    (hx : u.regs x = .num w) : ∃ t, Big (Stmt.block [.op (.dec x)]) u t ∧
      t.status = .running ∧ t.regs x = .num (w + -1) ∧ Frame u t [x] ∧ t.steps ≤ u.steps + 1 := by
  refine ⟨_, Big.block_cons (Big.op _ _ ?_) (Big.skip _), ?_, ?_, ?_, ?_⟩
  all_goals simp [exec, State.next, setReg, hx, hu]
  · omega
  · intro r hr; simp at hr; simp [setReg, hr]

/-- `u` after `(set! dst src)`. -/
theorem copy_regs (dst src : Reg) (u : State) (r : Reg) :
    (exec (Op.copy dst src).instr u).regs r = if r = dst then u.regs src else u.regs r := by
  simp [exec, State.next, setReg]

/-! ## The inner loops

They use the registers 0 `n`, 1 `zero`, 3 `b`, 4 `bmax`, 5 `i`, 6 `j`, 7 `k`,
8 `num` and 9 `den`. -/

/-- `add-one`: `num := num + k`. -/
def addOne : Stmt := loop 7 1 [.op (.dec 7), .op (.inc 8)]

theorem addOne_spec (s : State) (K : Nat) (v : Int) (hs : s.status = .running)
    (hk : s.regs 7 = .num (K : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 8 = .num v) :
    ∃ t, Big addOne s t ∧ t.status = .running ∧ t.regs 7 = .num 0 ∧
      t.regs 8 = .num (v + K) ∧ Frame s t [7, 8] ∧ t.steps ≤ s.steps + K * (1 + 3) + 1 := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := countLoop_spec 7 8 [] [.op (.inc 8)] 1 1 s
    (by decide) (by decide)
    (fun u w _ hu hx => by
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := incs_spec 8 1 u w hu hx
      exact ⟨t, ht, h1, h2, h3, by omega⟩) K v hs hk hz hx
  exact ⟨t, ht, h1, h2, by simpa using h3, h4, h5⟩

/-- `add-two`: `bmax := bmax + 2 k`. -/
def addTwo : Stmt := loop 7 1 [.op (.dec 7), .op (.inc 4), .op (.inc 4)]

theorem addTwo_spec (s : State) (K : Nat) (v : Int) (hs : s.status = .running)
    (hk : s.regs 7 = .num (K : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 4 = .num v) :
    ∃ t, Big addTwo s t ∧ t.status = .running ∧ t.regs 7 = .num 0 ∧
      t.regs 4 = .num (v + K * 2) ∧ Frame s t [7, 4] ∧ t.steps ≤ s.steps + K * (2 + 3) + 1 := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := countLoop_spec 7 4 [] [.op (.inc 4), .op (.inc 4)] 2 2 s
    (by decide) (by decide)
    (fun u w _ hu hx => by
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := incs_spec 4 2 u w hu hx
      exact ⟨t, ht, h1, h2, h3, by omega⟩) K v hs hk hz hx
  exact ⟨t, ht, h1, h2, h3, h4, h5⟩

/-- `take-one`: `den := den - k`. -/
def takeOne : Stmt := loop 7 1 [.op (.dec 7), .op (.dec 9)]

theorem takeOne_spec (s : State) (K : Nat) (v : Int) (hs : s.status = .running)
    (hk : s.regs 7 = .num (K : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 9 = .num v) :
    ∃ t, Big takeOne s t ∧ t.status = .running ∧ t.regs 7 = .num 0 ∧
      t.regs 9 = .num (v + K * -1) ∧ Frame s t [7, 9] ∧ t.steps ≤ s.steps + K * (1 + 3) + 1 :=
  countLoop_spec 7 9 [] [.op (.dec 9)] (-1) 1 s (by decide) (by decide)
    (fun u w _ hu hx => dec_spec 9 u w hu hx) K v hs hk hz hx

/-- `add-four`: `den := den + 4 j`. -/
def addFour : Stmt := loop 6 1 (.op (.dec 6) :: List.replicate 4 (.op (.inc 9)))

theorem addFour_spec (s : State) (J : Nat) (v : Int) (hs : s.status = .running)
    (hk : s.regs 6 = .num (J : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 9 = .num v) :
    ∃ t, Big addFour s t ∧ t.status = .running ∧ t.regs 6 = .num 0 ∧
      t.regs 9 = .num (v + J * 4) ∧ Frame s t [6, 9] ∧ t.steps ≤ s.steps + J * (4 + 3) + 1 := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := countLoop_spec 6 9 [] (List.replicate 4 (.op (.inc 9)))
    4 4 s (by decide) (by decide)
    (fun u w _ hu hx => by
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := incs_spec 9 4 u w hu hx
      exact ⟨t, ht, h1, h2, h3, by omega⟩) J v hs hk hz hx
  exact ⟨t, ht, h1, h2, h3, h4, h5⟩

/-- `(set! dst src)` as a run. -/
theorem copy_run (dst src : Reg) (u : State) (hu : u.status = .running) :
    Big (.op (.copy dst src)) u (exec (Op.copy dst src).instr u) ∧
      (exec (Op.copy dst src).instr u).status = .running ∧
      (exec (Op.copy dst src).instr u).regs dst = u.regs src ∧
      Frame u (exec (Op.copy dst src).instr u) [dst] ∧
      (exec (Op.copy dst src).instr u).steps = u.steps + 1 := by
  refine ⟨Big.op _ _ (by simp [exec, State.next, hu]), by simp [exec, State.next, hu],
    by simp [exec, State.next, setReg], ?_, by simp [exec, State.next]⟩
  intro r hr; simp at hr; simp [exec, State.next, setReg, hr]

/-- `add-n`: `num := num + n j`. -/
def addN : Stmt := loop 6 1 [.op (.dec 6), .op (.copy 7 0), addOne]

theorem addN_spec (s : State) (n J : Nat) (v : Int) (hs : s.status = .running)
    (hn : s.regs 0 = .num (n : Int)) (hj : s.regs 6 = .num (J : Int)) (hz : s.regs 1 = .num 0)
    (hx : s.regs 8 = .num v) :
    ∃ t, Big addN s t ∧ t.status = .running ∧ t.regs 6 = .num 0 ∧
      t.regs 8 = .num (v + J * n) ∧ Frame s t [6, 8, 7] ∧
      t.steps ≤ s.steps + J * (1 + (n * (1 + 3) + 1) + 3) + 1 :=
  countLoop_spec 6 8 [7] [.op (.copy 7 0), addOne] (n : Int) (1 + (n * (1 + 3) + 1)) s
    (by decide) (by decide)
    (fun u w hf hu hx => by
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 7 0 u hu
      obtain ⟨t, ht, h1, -, h2, h3, h4⟩ := addOne_spec _ n w r1
        (by rw [k1, hf 0 (by decide), hn]) (by rw [f1 1 (by decide), hf 1 (by decide), hz])
        (by rw [f1 8 (by decide), hx])
      exact ⟨t, Big.block_cons b1 (Big.block_cons ht (Big.skip _)), h1, h2,
        Frame.trans (Frame.mono f1 (by simp)) (Frame.mono h3 (by simp)), by omega⟩)
    J v hs hj hz hx

/-- `add-nb`: `num := num + n b i`. -/
def addNB : Stmt := loop 5 1 [.op (.dec 5), .op (.copy 6 3), addN]

theorem addNB_spec (s : State) (n b I : Nat) (v : Int) (hs : s.status = .running)
    (hn : s.regs 0 = .num (n : Int)) (hb : s.regs 3 = .num (b : Int))
    (hi : s.regs 5 = .num (I : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 8 = .num v) :
    ∃ t, Big addNB s t ∧ t.status = .running ∧ t.regs 5 = .num 0 ∧
      t.regs 8 = .num (v + I * (b * n)) ∧ Frame s t [5, 8, 6, 7] ∧
      t.steps ≤ s.steps + I * (1 + (b * (1 + (n * (1 + 3) + 1) + 3) + 1) + 3) + 1 :=
  countLoop_spec 5 8 [6, 7] [.op (.copy 6 3), addN] ((b : Int) * n)
    (1 + (b * (1 + (n * (1 + 3) + 1) + 3) + 1)) s (by decide) (by decide)
    (fun u w hf hu hx => by
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 6 3 u hu
      obtain ⟨t, ht, h1, -, h2, h3, h4⟩ := addN_spec _ n b w r1
        (by rw [f1 0 (by decide), hf 0 (by decide), hn]) (by rw [k1, hf 3 (by decide), hb])
        (by rw [f1 1 (by decide), hf 1 (by decide), hz]) (by rw [f1 8 (by decide), hx])
      exact ⟨t, Big.block_cons b1 (Big.block_cons ht (Big.skip _)), h1, h2,
        Frame.trans (Frame.mono f1 (by simp)) (Frame.mono h3 (by simp)), by omega⟩)
    I v hs hi hz hx

/-- `take-n`: `den := den - n i`. -/
def takeN : Stmt := loop 5 1 [.op (.dec 5), .op (.copy 7 0), takeOne]

theorem takeN_spec (s : State) (n I : Nat) (v : Int) (hs : s.status = .running)
    (hn : s.regs 0 = .num (n : Int)) (hi : s.regs 5 = .num (I : Int)) (hz : s.regs 1 = .num 0)
    (hx : s.regs 9 = .num v) :
    ∃ t, Big takeN s t ∧ t.status = .running ∧ t.regs 5 = .num 0 ∧
      t.regs 9 = .num (v + I * (n * -1)) ∧ Frame s t [5, 9, 7] ∧
      t.steps ≤ s.steps + I * (1 + (n * (1 + 3) + 1) + 3) + 1 :=
  countLoop_spec 5 9 [7] [.op (.copy 7 0), takeOne] ((n : Int) * -1) (1 + (n * (1 + 3) + 1)) s
    (by decide) (by decide)
    (fun u w hf hu hx => by
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 7 0 u hu
      obtain ⟨t, ht, h1, -, h2, h3, h4⟩ := takeOne_spec _ n w r1
        (by rw [k1, hf 0 (by decide), hn]) (by rw [f1 1 (by decide), hf 1 (by decide), hz])
        (by rw [f1 9 (by decide), hx])
      exact ⟨t, Big.block_cons b1 (Big.block_cons ht (Big.skip _)), h1, h2,
        Frame.trans (Frame.mono f1 (by simp)) (Frame.mono h3 (by simp)), by omega⟩)
    I v hs hi hz hx

/-- `make-bmax`: `bmax := bmax + 2 n i`. -/
def makeB : Stmt := loop 5 1 [.op (.dec 5), .op (.copy 7 0), addTwo]

theorem makeB_spec (s : State) (n I : Nat) (v : Int) (hs : s.status = .running)
    (hn : s.regs 0 = .num (n : Int)) (hi : s.regs 5 = .num (I : Int)) (hz : s.regs 1 = .num 0)
    (hx : s.regs 4 = .num v) :
    ∃ t, Big makeB s t ∧ t.status = .running ∧ t.regs 5 = .num 0 ∧
      t.regs 4 = .num (v + I * (n * 2)) ∧ Frame s t [5, 4, 7] ∧
      t.steps ≤ s.steps + I * (1 + (n * (2 + 3) + 1) + 3) + 1 :=
  countLoop_spec 5 4 [7] [.op (.copy 7 0), addTwo] ((n : Int) * 2) (1 + (n * (2 + 3) + 1)) s
    (by decide) (by decide)
    (fun u w hf hu hx => by
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 7 0 u hu
      obtain ⟨t, ht, h1, -, h2, h3, h4⟩ := addTwo_spec _ n w r1
        (by rw [k1, hf 0 (by decide), hn]) (by rw [f1 1 (by decide), hf 1 (by decide), hz])
        (by rw [f1 4 (by decide), hx])
      exact ⟨t, Big.block_cons b1 (Big.block_cons ht (Big.skip _)), h1, h2,
        Frame.trans (Frame.mono f1 (by simp)) (Frame.mono h3 (by simp)), by omega⟩)
    I v hs hi hz hx

/-- `add-4b-n`: `den := den + (4 b - n) i`. -/
def add4bn : Stmt := loop 5 1 [.op (.dec 5), .op (.copy 6 3), addFour, .op (.copy 7 0), takeOne]

theorem add4bn_spec (s : State) (n b I : Nat) (v : Int) (hs : s.status = .running)
    (hn : s.regs 0 = .num (n : Int)) (hb : s.regs 3 = .num (b : Int))
    (hi : s.regs 5 = .num (I : Int)) (hz : s.regs 1 = .num 0) (hx : s.regs 9 = .num v) :
    ∃ t, Big add4bn s t ∧ t.status = .running ∧ t.regs 5 = .num 0 ∧
      t.regs 9 = .num (v + I * ((b : Int) * 4 + n * -1)) ∧ Frame s t [5, 9, 6, 7] ∧
      t.steps ≤ s.steps + I * (1 + (b * (4 + 3) + 1) + 1 + (n * (1 + 3) + 1) + 3) + 1 :=
  countLoop_spec 5 9 [6, 7] [.op (.copy 6 3), addFour, .op (.copy 7 0), takeOne]
    ((b : Int) * 4 + n * -1) (1 + (b * (4 + 3) + 1) + 1 + (n * (1 + 3) + 1)) s
    (by decide) (by decide)
    (fun u w hf hu hx => by
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 6 3 u hu
      obtain ⟨t, ht, h1, -, h2, h3, h4⟩ := addFour_spec _ b w r1
        (by rw [k1, hf 3 (by decide), hb]) (by rw [f1 1 (by decide), hf 1 (by decide), hz])
        (by rw [f1 9 (by decide), hx])
      obtain ⟨b2, r2, k2, f2, s2⟩ := copy_run 7 0 t h1
      obtain ⟨t', ht', h1', -, h2', h3', h4'⟩ := takeOne_spec _ n _ r2
        (by rw [k2, h3 0 (by decide), f1 0 (by decide), hf 0 (by decide), hn])
        (by rw [f2 1 (by decide), h3 1 (by decide), f1 1 (by decide), hf 1 (by decide), hz])
        (by rw [f2 9 (by decide), h2])
      refine ⟨t', Big.block_cons b1 (Big.block_cons ht (Big.block_cons b2
        (Big.block_cons ht' (Big.skip _)))), h1', by rw [h2']; congr 1; omega,
        Frame.trans (Frame.mono f1 (by simp)) (Frame.trans (Frame.mono h3 (by simp))
          (Frame.trans (Frame.mono f2 (by simp)) (Frame.mono h3' (by simp)))), by omega⟩)
    I v hs hi hz hx

/-! ## The divisibility test -/

open BetterBound.Problems.Prime (countDown countDown_spec CountRegs Says)

/-- `count-down` when `den` holds `D ≤ 0`: `count` only goes down and never
reaches 0 again, so it ends at `C - L`. -/
theorem countDown_nonpos (D : Int) : ∀ (L : Nat) (C : Int) (s : State), C ≤ 0 →
    s.status = .running → s.regs 10 = .num (L : Int) → s.regs 11 = .num C →
    s.regs 9 = .num D → s.regs 1 = .num 0 →
    ∃ t, Big (countDown 10 11 9 1) s t ∧ t.status = .running ∧ t.regs 11 = .num (C - L) ∧
      Frame s t [10, 11] ∧ t.steps = s.steps + 6 * L + 1 := by
  intro L
  induction L with
  | zero =>
    intro C s hC hs hl hc hd hz
    exact ⟨tick s 1, Big.fix_done (Big.ite_ne_false hl hz rfl (Big.skip _)), by simp [hs],
      by simpa using hc, fun r _ => rfl, by simp⟩
  | succ L ih =>
    intro C s hC hs hl hc hd hz
    let u0 := exec (Op.dec 11).instr (exec (Op.dec 10).instr (tick s 1))
    have hu0r : u0.status = .running := by simp [u0, exec, State.next, setReg, hs, hl, hc]
    have hu0l : u0.regs 10 = .num (L : Int) := by simp [u0, exec, State.next, setReg, hl, hc]
    have hu0c : u0.regs 11 = .num (C - 1) := by simp [u0, exec, State.next, setReg, hl, hc]
    have hu0f : Frame s u0 [10, 11] := by
      intro r hr; simp at hr; simp [u0, exec, State.next, setReg, hl, hc, hr.1, hr.2]
    have hu0s : u0.steps = s.steps + 3 := by simp [u0, exec, State.next, setReg, tick, hl, hc]
    have hround : BigK (.ite (.ne 10 1)
        (Stmt.block [.op (.dec 10), .op (.dec 11),
          .ite (.eq 11 1) (.op (.copy 11 9)) .skip, .again]) .skip) s
        (tick (tick (tick u0 1) 1) 1) true := by
      have := BigK.ite_ne_true (e := Stmt.skip) hl hz (by omega)
        (BigK.seq (Big.op _ _ (by simp [exec, State.next, hs, hl]))
          (BigK.seq (Big.op _ _ hu0r)
            (BigK.seq (Big.ite_eq_false (t := .op (.copy 11 9)) (m := C - 1) (n := 0) hu0c
              (by rw [hu0f 1 (by decide), hz]) (by omega) (Big.skip _))
              (BigK.again _ (by rw [tick_status, tick_status]; exact hu0r)))))
      exact this
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := ih (C - 1) (tick (tick (tick u0 1) 1) 1) (by omega)
      (by simp [hu0r]) (by simp [hu0l]) (by simp [hu0c])
      (by simp [hu0f 9 (by decide), hd]) (by simp [hu0f 1 (by decide), hz])
    refine ⟨t, Big.fix_again hround ht, h1, by rw [h2]; congr 1; omega, ?_, ?_⟩
    · intro r hr; rw [h3 r hr]; simp [hu0f r hr]
    · rw [h4]; simp [hu0s]; omega

/-- `(set! dst k)` as a run. -/
theorem const_run (dst : Reg) (k : Nat) (u : State) (hu : u.status = .running) :
    Big (.op (.const dst k)) u (exec (Op.const dst k).instr u) ∧
      (exec (Op.const dst k).instr u).status = .running ∧
      (exec (Op.const dst k).instr u).regs dst = .num (k : Int) ∧
      Frame u (exec (Op.const dst k).instr u) [dst] ∧
      (exec (Op.const dst k).instr u).steps = u.steps + 1 := by
  refine ⟨Big.op _ _ (by simp [exec, State.next, hu]), by simp [exec, State.next, hu],
    by simp [exec, State.next, setReg], ?_, by simp [exec, State.next]⟩
  intro r hr; simp at hr; simp [exec, State.next, setReg, hr]

/-! ## One pair (a, b) -/

/-- `(begin (set! fa a) (set! fb b) (set! fnum num) (set! fden den))`: write
down the good pair. -/
def record : Stmt :=
  Stmt.block [.op (.copy 12 2), .op (.copy 13 3), .op (.copy 14 8), .op (.copy 15 9)]

/-- The forms of `try-b` for one `b`: work out `num = nab` and
`den = 4ab - na - nb`, test whether `den` is at least 1 and divides `num`, write
the pair down if it does, and move on to `b - 1`. -/
def tryBBody : List Stmt :=
  [.op (.const 8 0), .op (.copy 5 2), addNB, .op (.const 9 0), .op (.copy 5 2), add4bn,
    .op (.copy 5 3), takeN, .op (.copy 10 8), .op (.copy 11 9), countDown 10 11 9 1,
    .ite (.eq 11 9) record .skip, .op (.dec 3)]

/-- The registers 12 to 15 hold the pair (a, b), with `fnum = nab` and
`fden = 4ab - na - nb`. -/
def Holds (n a b : Nat) (s : State) : Prop :=
  s.regs 12 = .num (a : Int) ∧ s.regs 13 = .num (b : Int) ∧
    s.regs 14 = .num ((n * a * b : Nat) : Int) ∧
    s.regs 15 = .num ((4 * a * b - (n * a + n * b) : Nat) : Int)

theorem record_run (u : State) (hu : u.status = .running) :
    ∃ t, Big record u t ∧ t.status = .running ∧ t.regs 12 = u.regs 2 ∧
      t.regs 13 = u.regs 3 ∧ t.regs 14 = u.regs 8 ∧ t.regs 15 = u.regs 9 ∧
      Frame u t [12, 13, 14, 15] ∧ t.steps = u.steps + 4 := by
  obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 12 2 u hu
  obtain ⟨b2, r2, k2, f2, s2⟩ := copy_run 13 3 _ r1
  obtain ⟨b3, r3, k3, f3, s3⟩ := copy_run 14 8 _ r2
  obtain ⟨b4, r4, k4, f4, s4⟩ := copy_run 15 9 _ r3
  refine ⟨_, Big.block_cons b1 (Big.block_cons b2 (Big.block_cons b3
    (Big.block_cons b4 (Big.skip _)))), r4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f4 12 (by decide), f3 12 (by decide), f2 12 (by decide), k1]
  · rw [f4 13 (by decide), f3 13 (by decide), k2, f1 3 (by decide)]
  · rw [f4 14 (by decide), k3, f2 8 (by decide), f1 8 (by decide)]
  · rw [k4, f3 9 (by decide), f2 9 (by decide), f1 9 (by decide)]
  · intro r hr
    simp at hr
    rw [f4 r (by simp [hr]), f3 r (by simp [hr]), f2 r (by simp [hr]), f1 r (by simp [hr])]
  · omega

/-- The test at the end of one pair: `count-down`, then write the pair down if
`count` is back at `den`. From `left = N ≥ 1` and `count = den = d`, it writes
the pair down exactly when `4ab - na - nb` is at least 1 and divides `N`. -/
theorem test_spec (u : State) (n a b : Nat) (hs : u.status = .running)
    (hN : 1 ≤ n * a * b) (hz : u.regs 1 = .num 0)
    (ha : u.regs 2 = .num (a : Int)) (hb : u.regs 3 = .num (b : Int))
    (h8 : u.regs 8 = .num ((n * a * b : Nat) : Int))
    (hl : u.regs 10 = .num ((n * a * b : Nat) : Int))
    (hc : u.regs 11 = .num (((4 * a * b : Nat) : Int) - ((n * a + n * b : Nat) : Int)))
    (hd : u.regs 9 = .num (((4 * a * b : Nat) : Int) - ((n * a + n * b : Nat) : Int))) :
    ∃ t, Big (Stmt.block [countDown 10 11 9 1, .ite (.eq 11 9) record .skip]) u t ∧
      t.status = .running ∧
      ((Good n a b ∧ Holds n a b t) ∨ (¬ Good n a b ∧ Frame u t [10, 11])) ∧
      Frame u t [10, 11, 12, 13, 14, 15] ∧ t.steps ≤ u.steps + 6 * (n * a * b) + 6 := by
  by_cases h : n * a + n * b < 4 * a * b
  · have hD : ((4 * a * b : Nat) : Int) - ((n * a + n * b : Nat) : Int) =
        ((4 * a * b - (n * a + n * b) : Nat) : Int) := by omega
    rw [hD] at hc hd
    obtain ⟨t, ht, h1, -, h3, h4, h5, h6⟩ := countDown_spec (left := 10) (count := 11) (d := 9)
      (zero := 1) ⟨by decide, by decide, by decide, by decide, by decide⟩
      (4 * a * b - (n * a + n * b)) (n * a * b) (4 * a * b - (n * a + n * b)) u (by omega)
      (Nat.le_refl _) hs hl hc hd hz
    rw [Nat.sub_self, Nat.zero_add] at h4
    have h9 : t.regs 9 = .num ((4 * a * b - (n * a + n * b) : Nat) : Int) := by
      rw [h5 9 (by decide) (by decide), hd]
    by_cases hm : n * a * b % (4 * a * b - (n * a + n * b)) = 0
    · rw [hm, Nat.sub_zero] at h4
      have hg : Good n a b := ⟨h, hm⟩
      obtain ⟨t', b1, r1, k12, k13, k14, k15, f1, s1⟩ := record_run (tick t 1) (by simp [h1])
      refine ⟨t', Big.block_cons ht (Big.block_cons (Big.ite_eq_true h4 h9 rfl b1) (Big.skip _)),
        r1, Or.inl ⟨hg, ?_, ?_, ?_, ?_⟩, ?_, by rw [s1]; simp; omega⟩
      · rw [k12, tick_regs, h5 2 (by decide) (by decide), ha]
      · rw [k13, tick_regs, h5 3 (by decide) (by decide), hb]
      · rw [k14, tick_regs, h5 8 (by decide) (by decide), h8]
      · rw [k15, tick_regs, h9]
      · intro r hr; simp at hr
        rw [f1 r (by simp [hr]), tick_regs, h5 r hr.1 hr.2.1]
    · have hg : ¬ Good n a b := fun g => hm g.2
      have hlt := Nat.mod_lt (n * a * b) (show 0 < 4 * a * b - (n * a + n * b) by omega)
      refine ⟨_, Big.block_cons ht (Big.block_cons (Big.ite_eq_false (t := record) h4 h9
        (by omega) (Big.skip _)) (Big.skip _)), by simp [h1], Or.inr ⟨hg, ?_⟩, ?_,
        by simp; omega⟩
      · intro r hr; simp at hr; simp [h5 r hr.1 hr.2]
      · intro r hr; simp at hr; simp [h5 r hr.1 hr.2.1]
  · have hg : ¬ Good n a b := fun g => h g.1
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := countDown_nonpos
      (((4 * a * b : Nat) : Int) - ((n * a + n * b : Nat) : Int)) (n * a * b) _ u (by omega)
      hs hl hc hd hz
    have h9 : t.regs 9 = .num (((4 * a * b : Nat) : Int) - ((n * a + n * b : Nat) : Int)) := by
      rw [h3 9 (by decide), hd]
    refine ⟨_, Big.block_cons ht (Big.block_cons (Big.ite_eq_false (t := record) h2 h9
      (by omega) (Big.skip _)) (Big.skip _)), by simp [h1], Or.inr ⟨hg, ?_⟩, ?_, by simp; omega⟩
    · intro r hr; simp [h3 r hr]
    · intro r hr; simp at hr; simp [h3 r (by simp [hr.1, hr.2.1])]

/-- One round of `try-b` for the pair (a, b + 1): `b` goes down by one, and the
pair is written down if it is good. -/
theorem round_spec (u : State) (n a b : Nat) (hn1 : 1 ≤ n) (ha1 : 1 ≤ a)
    (hs : u.status = .running) (hn : u.regs 0 = .num (n : Int)) (hz : u.regs 1 = .num 0)
    (ha : u.regs 2 = .num (a : Int)) (hb : u.regs 3 = .num ((b + 1 : Nat) : Int)) :
    ∃ t, Big (Stmt.block tryBBody) u t ∧ t.status = .running ∧ t.regs 3 = .num (b : Int) ∧
      ((Good n a (b + 1) ∧ Holds n a (b + 1) t) ∨
        (¬ Good n a (b + 1) ∧ ∀ r : Nat, 12 ≤ r → r ≤ 15 → t.regs r = u.regs r)) ∧
      Frame u t [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧
      t.steps ≤ u.steps + (10 * (n * a * (b + 1)) + 12 * (a * (b + 1)) + 4 * (n * a) + 12 * a +
        4 * (n * (b + 1)) + 5 * (b + 1) + 17) := by
  -- `num := 0`, `i := a`, then `add-nb`
  obtain ⟨b1, r1, k1, f1, s1⟩ := const_run 8 0 u hs
  obtain ⟨b2, r2, k2, f2, s2⟩ := copy_run 5 2 _ r1
  obtain ⟨t3, b3, r3, -, k3, f3, s3⟩ := addNB_spec _ n (b + 1) a 0 r2
    (by rw [f2 0 (by decide), f1 0 (by decide), hn]) (by rw [f2 3 (by decide), f1 3 (by decide), hb])
    (by rw [k2, f1 2 (by decide), ha]) (by rw [f2 1 (by decide), f1 1 (by decide), hz])
    (by rw [f2 8 (by decide), k1]; rfl)
  -- `den := 0`, `i := a`, then `add-4b-n`
  obtain ⟨b4, r4, k4, f4, s4⟩ := const_run 9 0 _ r3
  obtain ⟨b5, r5, k5, f5, s5⟩ := copy_run 5 2 _ r4
  have g0 : t3.regs 0 = .num (n : Int) := by
    rw [f3 0 (by decide), f2 0 (by decide), f1 0 (by decide), hn]
  have g1 : t3.regs 1 = .num 0 := by
    rw [f3 1 (by decide), f2 1 (by decide), f1 1 (by decide), hz]
  have g2 : t3.regs 2 = .num (a : Int) := by
    rw [f3 2 (by decide), f2 2 (by decide), f1 2 (by decide), ha]
  have g3 : t3.regs 3 = .num ((b + 1 : Nat) : Int) := by
    rw [f3 3 (by decide), f2 3 (by decide), f1 3 (by decide), hb]
  obtain ⟨t6, b6, r6, -, k6, f6, s6⟩ := add4bn_spec _ n (b + 1) a 0 r5
    (by rw [f5 0 (by decide), f4 0 (by decide), g0]) (by rw [f5 3 (by decide), f4 3 (by decide), g3])
    (by rw [k5, f4 2 (by decide), g2]) (by rw [f5 1 (by decide), f4 1 (by decide), g1])
    (by rw [f5 9 (by decide), k4]; rfl)
  -- `i := b`, then `take-n`
  obtain ⟨b7, r7, k7, f7, s7⟩ := copy_run 5 3 _ r6
  have e6 : ∀ r, r ∉ [5, 9, 6, 7] → r ∉ [9] → r ∉ [5] → t6.regs r = t3.regs r := by
    intro r h1 h2 h3; rw [f6 r h1, f5 r h3, f4 r h2]
  obtain ⟨t8, b8, r8, -, k8, f8, s8⟩ := takeN_spec _ n (b + 1) _ r7
    (by rw [f7 0 (by decide), e6 0 (by decide) (by decide) (by decide), g0])
    (by rw [k7, e6 3 (by decide) (by decide) (by decide), g3])
    (by rw [f7 1 (by decide), e6 1 (by decide) (by decide) (by decide), g1])
    (by rw [f7 9 (by decide), k6])
  -- `left := num`, `count := den`, then the test
  obtain ⟨b9, r9, k9, f9, s9⟩ := copy_run 10 8 _ r8
  obtain ⟨b10, r10, k10, f10, s10⟩ := copy_run 11 9 _ r9
  have hN : 1 ≤ n * a * (b + 1) := Nat.mul_pos (Nat.mul_pos hn1 ha1) (by omega)
  have hden : (0 : Int) + a * (((b + 1 : Nat) : Int) * 4 + n * -1) + (b + 1 : Nat) * (n * -1) =
      ((4 * a * (b + 1) : Nat) : Int) - ((n * a + n * (b + 1) : Nat) : Int) := by
    push_cast; grind
  have hnum : (0 : Int) + a * (((b + 1 : Nat) : Int) * n) = ((n * a * (b + 1) : Nat) : Int) := by
    push_cast; grind
  have e8 : ∀ r, r ∉ [5, 9, 7] → r ∉ [5] → r ∉ [5, 9, 6, 7] → r ∉ [9] → r ∉ [5] →
      t8.regs r = t3.regs r := by
    intro r h1 h2 h3 h4 h5; rw [f8 r h1, f7 r h2, e6 r h3 h4 h5]
  obtain ⟨t12, b12, r12, k12, f12, s12⟩ := test_spec _ n a (b + 1) r10 hN
    (by rw [f10 1 (by decide), f9 1 (by decide), f8 1 (by decide), f7 1 (by decide),
      e6 1 (by decide) (by decide) (by decide), g1])
    (by rw [f10 2 (by decide), f9 2 (by decide), e8 2 (by decide) (by decide) (by decide)
      (by decide) (by decide), g2])
    (by rw [f10 3 (by decide), f9 3 (by decide), e8 3 (by decide) (by decide) (by decide)
      (by decide) (by decide), g3])
    (by rw [f10 8 (by decide), f9 8 (by decide), e8 8 (by decide) (by decide) (by decide)
      (by decide) (by decide), k3, hnum])
    (by rw [f10 10 (by decide), k9, e8 8 (by decide) (by decide) (by decide) (by decide)
      (by decide), k3, hnum])
    (by rw [k10, f9 9 (by decide), k8, hden])
    (by rw [f10 9 (by decide), f9 9 (by decide), k8, hden])
  -- `b := b - 1`
  obtain ⟨t13, b13, r13, k13, f13, s13⟩ := dec_spec 3 t12 (b + 1 : Nat) r12
    (by rw [f12 3 (by decide), f10 3 (by decide), f9 3 (by decide), f8 3 (by decide),
      f7 3 (by decide), e6 3 (by decide) (by decide) (by decide), g3])
  have e13 : ∀ r : Nat, 12 ≤ r → r ≤ 15 → t13.regs r = t12.regs r := by
    intro r h1 h2
    have : r ≠ 3 := by omega
    exact f13 r (by simp [this])
  refine ⟨t13, ?_, r13, by rw [k13]; congr 1; omega, ?_, ?_, ?_⟩
  · simp only [tryBBody]
    exact Big.block_cons b1 (Big.block_cons b2 (Big.block_cons b3 (Big.block_cons b4
      (Big.block_cons b5 (Big.block_cons b6 (Big.block_cons b7 (Big.block_cons b8
        (Big.block_cons b9 (Big.block_cons b10 (Big.block_append b12 b13))))))))))
  · rcases k12 with ⟨hg, h12, h13, h14, h15⟩ | ⟨hg, hf⟩
    · exact Or.inl ⟨hg, by rw [e13 12 (by omega) (by omega), h12],
        by rw [e13 13 (by omega) (by omega), h13], by rw [e13 14 (by omega) (by omega), h14],
        by rw [e13 15 (by omega) (by omega), h15]⟩
    · refine Or.inr ⟨hg, fun r h1 h2 => ?_⟩
      have hr : r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by omega
      obtain ⟨h3, h5, h6, h7, h8, h9, h10, h11⟩ := hr
      rw [e13 r h1 h2, hf r (by simp [h10, h11]), f10 r (by simp [h11]),
        f9 r (by simp [h10]), f8 r (by simp [h5, h9, h7]), f7 r (by simp [h5]),
        e6 r (by simp [h5, h9, h6, h7]) (by simp [h9]) (by simp [h5]),
        f3 r (by simp [h5, h8, h6, h7]), f2 r (by simp [h5]), f1 r (by simp [h8])]
  · intro r hr
    simp at hr
    obtain ⟨h3, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hr
    rw [f13 r (by simp [h3]), f12 r (by simp [h10, h11, h12, h13, h14, h15]), f10 r (by simp [h11]),
      f9 r (by simp [h10]), f8 r (by simp [h5, h9, h7]), f7 r (by simp [h5]),
      e6 r (by simp [h5, h9, h6, h7]) (by simp [h9]) (by simp [h5]),
      f3 r (by simp [h5, h8, h6, h7]), f2 r (by simp [h5]), f1 r (by simp [h8])]
  · grind


/-! ## The search over b -/

/-- `try-b`. -/
def tryB : Stmt := loop 3 1 tryBBody

/-- What the answer says while `try-b` runs with `i` values of b left: some good
pair has a larger a, or this a and a b above `i`. -/
def Below (n a B i : Nat) : Prop :=
  ∃ a' b', 1 ≤ b' ∧ b' ≤ B ∧ ((a < a' ∧ a' ≤ n) ∨ (a' = a ∧ i < b')) ∧ Good n a' b'

theorem below_step {n a B i : Nat} (hi : i + 1 ≤ B) :
    Below n a B i ↔ Below n a B (i + 1) ∨ Good n a (i + 1) := by
  constructor
  · rintro ⟨a', b', h1, h2, h3, h4⟩
    by_cases h : a' = a ∧ b' = i + 1
    · obtain ⟨rfl, rfl⟩ := h; exact Or.inr h4
    · exact Or.inl ⟨a', b', h1, h2, by omega, h4⟩
  · rintro (⟨a', b', h1, h2, h3, h4⟩ | h)
    · exact ⟨a', b', h1, h2, by omega, h4⟩
    · exact ⟨a, i + 1, by omega, hi, by omega, h⟩

/-- What registers 12 to 15 say about the question `q`, whether some pair in the
part searched so far is good: `fa` is still 0 and none is, or they hold a good
pair with `1 ≤ a ≤ n` and `1 ≤ b ≤ B`. -/
def Rec (n B : Nat) (q : Prop) (s : State) : Prop :=
  (s.regs 12 = .num 0 ∧ ¬ q) ∨
    ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ B ∧ Good n a b ∧ Holds n a b s

theorem Rec.congr {n B : Nat} {q q' : Prop} {s t : State} (hq : q ↔ q')
    (h : ∀ r : Nat, 12 ≤ r → r ≤ 15 → t.regs r = s.regs r) (hs : Rec n B q s) :
    Rec n B q' t := by
  rcases hs with ⟨h12, hn⟩ | ⟨a, b, h1, h2, h3, h4, h5, h12, h13, h14, h15⟩
  · exact Or.inl ⟨by rw [h 12 (by omega) (by omega), h12], fun h' => hn (hq.2 h')⟩
  · exact Or.inr ⟨a, b, h1, h2, h3, h4, h5, by rw [h 12 (by omega) (by omega), h12],
      by rw [h 13 (by omega) (by omega), h13], by rw [h 14 (by omega) (by omega), h14],
      by rw [h 15 (by omega) (by omega), h15]⟩

/-- After one more pair (a, b) is tested. -/
theorem rec_update {n B a b : Nat} {q q' : Prop} {s t : State} (hq : q' ↔ q ∨ Good n a b)
    (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbB : b ≤ B) (hs : Rec n B q s)
    (ht : (Good n a b ∧ Holds n a b t) ∨
      (¬ Good n a b ∧ ∀ r : Nat, 12 ≤ r → r ≤ 15 → t.regs r = s.regs r)) : Rec n B q' t := by
  rcases ht with ⟨hg, hh⟩ | ⟨hg, hf⟩
  · exact Or.inr ⟨a, b, ha, han, hb, hbB, hg, hh⟩
  · exact Rec.congr ⟨fun h => hq.2 (Or.inl h), fun h => (hq.1 h).resolve_right hg⟩ hf hs

/-- `Rec` looks only at registers 12 to 15, which `tick` keeps. -/
theorem Rec.tick {n B : Nat} {q : Prop} {s : State} (h : Rec n B q s) (k : Nat) :
    Rec n B q (Lang.tick s k) := Rec.congr Iff.rfl (fun _ _ _ => rfl) h

/-- The most one round of `try-b` costs, with `a ≤ n` and `b ≤ B`. -/
def roundCost (n B : Nat) : Nat :=
  10 * (n * n * B) + 12 * (n * B) + 4 * (n * n) + 12 * n + 4 * (n * B) + 5 * B + 18

/-- `try-b` from `b = B`: it tries every b from B down to 1 with this a, and
registers 12 to 15 end up saying whether a good pair has a larger a, or this a. -/
theorem tryB_spec (s : State) (n a B : Nat) (hn1 : 1 ≤ n) (ha1 : 1 ≤ a) (han : a ≤ n)
    (hs : s.status = .running) (hn : s.regs 0 = .num (n : Int)) (hz : s.regs 1 = .num 0)
    (ha : s.regs 2 = .num (a : Int)) (hb : s.regs 3 = .num (B : Int))
    (hv : Rec n B (Below n a B B) s) :
    ∃ t, Big tryB s t ∧ t.status = .running ∧ Rec n B (Below n a B 0) t ∧
      Frame s t [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧
      t.steps ≤ s.steps + B * (roundCost n B + 1) + 1 := by
  obtain ⟨t, ht, ⟨h1, -, -, h4, h5, -⟩, hts⟩ := loop_spec (k := 3) (z := 1) (body := tryBBody)
    (fun i u => u.status = .running ∧ u.regs 3 = .num (i : Int) ∧ u.regs 1 = .num 0 ∧
      Frame s u [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧ Rec n B (Below n a B i) u ∧ i ≤ B)
    (roundCost n B)
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1, fun r hr => h.2.2.2.1 r hr, h.2.2.2.2.1.tick 1,
      h.2.2.2.2.2⟩)
    (by
      intro i u ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩
      obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := round_spec (tick u 1) n a i hn1 ha1
        (by simpa using hu1) (by rw [tick_regs, hu4 0 (by decide), hn]) (by simpa using hu3)
        (by rw [tick_regs, hu4 2 (by decide), ha]) (by simpa using hu2)
      refine ⟨t, ht, ⟨h1, h2, ?_, ?_, ?_, by omega⟩, ?_⟩
      · rw [h4 1 (by decide)]; simpa using hu3
      · intro r hr; rw [h4 r hr, tick_regs, hu4 r hr]
      · exact rec_update (below_step hu6) ha1 han (by omega) hu6 hu5 h3
      · have m1 : n * a * (i + 1) ≤ n * n * B :=
          Nat.mul_le_mul (Nat.mul_le_mul_left n han) hu6
        have m2 : a * (i + 1) ≤ n * B := Nat.mul_le_mul han hu6
        have m3 : n * a ≤ n * n := Nat.mul_le_mul_left n han
        have m4 : n * (i + 1) ≤ n * B := Nat.mul_le_mul_left n hu6
        simp only [tick_steps] at h5
        unfold roundCost
        omega)
    B s ⟨hs, hb, hz, Frame.refl _ _, hv, Nat.le_refl _⟩
  exact ⟨t, ht, h1, h5, h4, hts⟩

/-! ## The search over a -/

/-- `try-a`. -/
def tryA : Stmt := loop 2 1 [.op (.copy 3 4), tryB, .op (.dec 2)]

/-- What the answer says while `try-a` runs with `i` values of a left: some good
pair has an a above `i`. -/
def Above (n B i : Nat) : Prop :=
  ∃ a' b', 1 ≤ b' ∧ b' ≤ B ∧ (i < a' ∧ a' ≤ n) ∧ Good n a' b'

theorem below_top {n a B : Nat} : Below n a B B ↔ Above n B a := by
  constructor
  · rintro ⟨a', b', h1, h2, h3, h4⟩; exact ⟨a', b', h1, h2, by omega, h4⟩
  · rintro ⟨a', b', h1, h2, h3, h4⟩; exact ⟨a', b', h1, h2, by omega, h4⟩

theorem below_bottom {n i B : Nat} (hi : i + 1 ≤ n) : Below n (i + 1) B 0 ↔ Above n B i := by
  constructor
  · rintro ⟨a', b', h1, h2, h3, h4⟩; exact ⟨a', b', h1, h2, by omega, h4⟩
  · rintro ⟨a', b', h1, h2, h3, h4⟩; exact ⟨a', b', h1, h2, by omega, h4⟩

/-- `try-a` from `a = n`, with `bmax = B`: registers 12 to 15 end up saying
whether some pair with `1 ≤ a ≤ n` and `1 ≤ b ≤ B` is good. -/
theorem tryA_spec (s : State) (n B : Nat) (hn1 : 1 ≤ n)
    (hs : s.status = .running) (hn : s.regs 0 = .num (n : Int)) (hz : s.regs 1 = .num 0)
    (ha : s.regs 2 = .num (n : Int)) (hb : s.regs 4 = .num (B : Int))
    (hv : s.regs 12 = .num 0) :
    ∃ t, Big tryA s t ∧ t.status = .running ∧ Rec n B (Above n B 0) t ∧
      Frame s t [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧ t.steps ≤ s.steps + n * (B * (roundCost n B + 1) + 4 + 1) + 1 := by
  obtain ⟨t, ht, ⟨h1, -, -, -, -, h6, -, h8⟩, hts⟩ := loop_spec (k := 2) (z := 1)
    (body := [.op (.copy 3 4), tryB, .op (.dec 2)])
    (fun i u => u.status = .running ∧ u.regs 2 = .num (i : Int) ∧ u.regs 1 = .num 0 ∧
      u.regs 0 = .num (n : Int) ∧ u.regs 4 = .num (B : Int) ∧ Rec n B (Above n B i) u ∧
      i ≤ n ∧ Frame s u [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
    (B * (roundCost n B + 1) + 4)
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun i u h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.tick 1,
      h.2.2.2.2.2.2.1, fun r hr => h.2.2.2.2.2.2.2 r hr⟩)
    (by
      intro i u ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩
      obtain ⟨b1, r1, k1, f1, s1⟩ := copy_run 3 4 (tick u 1) (by simpa using hu1)
      obtain ⟨t2, b2, r2, h2, f2, s2⟩ := tryB_spec _ n (i + 1) B hn1 (by omega) hu7 r1
        (by rw [f1 0 (by decide), tick_regs, hu4]) (by rw [f1 1 (by decide), tick_regs, hu3])
        (by rw [f1 2 (by decide), tick_regs, hu2]) (by rw [k1, tick_regs, hu5])
        (Rec.congr below_top.symm (fun r h1 h2 => by
          have : r ≠ 3 := by omega
          rw [f1 r (by simp [this]), tick_regs]) hu6)
      obtain ⟨t3, b3, r3, k3, f3, s3⟩ := dec_spec 2 t2 ((i + 1 : Nat) : Int) r2
        (by rw [f2 2 (by decide), f1 2 (by decide), tick_regs, hu2])
      refine ⟨t3, Big.block_cons b1 (Big.block_cons b2 b3),
        ⟨r3, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩, ?_⟩
      · rw [k3]; congr 1; omega
      · rw [f3 1 (by decide), f2 1 (by decide), f1 1 (by decide), tick_regs, hu3]
      · rw [f3 0 (by decide), f2 0 (by decide), f1 0 (by decide), tick_regs, hu4]
      · rw [f3 4 (by decide), f2 4 (by decide), f1 4 (by decide), tick_regs, hu5]
      · exact Rec.congr (below_bottom hu7) (fun r h1 h2 => by
          have : r ≠ 2 := by omega
          rw [f3 r (by simp [this])]) h2
      · intro r hr
        simp at hr
        rw [f3 r (by simp [hr]), f2 r (by simp [hr]), f1 r (by simp [hr]), tick_regs,
          hu8 r (by simp [hr])]
      · simp only [tick_steps] at s1; omega)
    n s ⟨hs, ha, hz, hn, hb, Or.inl ⟨hv, fun ⟨_, _, _, _, ⟨h1, h2⟩, _⟩ => by omega⟩,
      Nat.le_refl _, Frame.refl _ _⟩
  exact ⟨t, ht, h1, h6, h8, hts⟩


end BetterBound.Problems.ErdosStraus
