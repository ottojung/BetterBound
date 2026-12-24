import BetterBound.SchemeSyntax
import BetterBound.Problems.Prime.Task

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

/-!
# Testing whether one number divides another, by counting

The pieces that the programs for `prime` and `goldbach` share, with their proofs.
The machine can only add or take away 1 and test two numbers for equality, so a
program finds whether `d` divides `n` the way a child would: it counts `n` down
to 0 one at a time, with a second counter that counts down from `d` and starts
again at `d` whenever it reaches 0. When `n` is used up, the second counter is
back at `d` exactly when `d` divides `n`.

* `countDown left count d zero` is the Scheme procedure

  ```scheme
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count d))
          (count-down))))
  ```

* `tryDivisors n d left count zero answer` tries every `d` from its starting
  value up to `n - 1` and stops at the first that divides `n`:

  ```scheme
  (define (try-divisors)
    (if (= d n)
        (set! answer 1)
        (begin
          (set! left n)
          (set! count d)
          (count-down)
          (if (not (= count d))
              (begin
                (set! d (+ d 1))
                (try-divisors))))))
  ```

Both are statements built from the numbers of the registers that hold their
variables, so any program can use them with its own registers. Their specs say
what happens to those registers and that every other register keeps its value.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.Prime

open BetterBound BetterBound.Lang BetterBound.Scheme

/-! ## Arithmetic facts -/

/-- Counting one more step: the remainder of `(D - 1) + (L + 1)` is that of `L`. -/
theorem mod_wrap (D L : Nat) (hD : 1 ≤ D) : (D - 1 + (L + 1)) % D = (D - D + L) % D := by
  have : D - 1 + (L + 1) = L + D := by omega
  rw [this, Nat.add_mod_right, Nat.sub_self, Nat.zero_add]

/-- `IsPrime n` holds when `n` is at least 2 and no `e` from 2 to `n - 1` divides it. -/
theorem isPrime_of_none {n : Nat} (h2 : 2 ≤ n) (h : ∀ e, 2 ≤ e → e < n → ¬ e ∣ n) :
    IsPrime n := by
  refine ⟨h2, fun e he => ?_⟩
  have hpos : 0 < n := by omega
  have hle := Nat.le_of_dvd hpos he
  by_cases h0 : e = 0
  · subst h0; rw [Nat.zero_dvd] at he; omega
  by_cases h1 : e = 1
  · exact Or.inl h1
  by_cases hn : e = n
  · exact Or.inr hn
  exact absurd he (h e (by omega) (by omega))

/-- A number with a divisor `e` from 2 to `n - 1` is not prime. -/
theorem not_isPrime_of_dvd {n e : Nat} (h2 : 2 ≤ e) (hn : e < n) (h : e ∣ n) : ¬ IsPrime n := by
  intro hp
  rcases hp.2 e h with h | h <;> omega

/-! ## `count-down` -/

/-- `count-down`, on the registers that hold `left`, `count`, `d` and `zero`. -/
def countDown (left count d zero : Reg) : Stmt :=
  .fix (.ite (.ne left zero)
    (Stmt.block [.op (.dec left), .op (.dec count),
      .ite (.eq count zero) (.op (.copy count d)) .skip, .again]) .skip)

/-- The four registers of `count-down` are different, so writing one changes no
other. -/
structure CountRegs (left count d zero : Reg) : Prop where
  lc : left ≠ count
  ld : left ≠ d
  lz : left ≠ zero
  cd : count ≠ d
  cz : count ≠ zero

/-- One round of `count-down` when `left` holds `L + 1`: both counters go down
by one, and `count` starts again at `d` when it reaches 0. It takes 6 steps. -/
theorem countDown_round {left count d zero : Reg} (hr : CountRegs left count d zero)
    (L C D : Nat) (hC : 1 ≤ C) (s : State) (hs : s.status = .running)
    (hl : s.regs left = .num ((L + 1 : Nat) : Int)) (hc : s.regs count = .num (C : Int))
    (hd : s.regs d = .num (D : Int)) (hz : s.regs zero = .num 0) :
    ∃ u, BigK (.ite (.ne left zero)
      (Stmt.block [.op (.dec left), .op (.dec count),
        .ite (.eq count zero) (.op (.copy count d)) .skip, .again]) .skip) s u true ∧
      u.status = .running ∧ u.heap = s.heap ∧
      u.regs left = .num (L : Int) ∧
      u.regs count = .num (((if C = 1 then D else C - 1) : Nat) : Int) ∧
      (∀ r, r ≠ left → r ≠ count → u.regs r = s.regs r) ∧ u.steps = s.steps + 6 := by
  obtain ⟨hlc, hld, hlz, hcd, hcz⟩ := hr
  have hzl : zero ≠ left := fun h => hlz h.symm
  have hzc : zero ≠ count := fun h => hcz h.symm
  have hcl : count ≠ left := fun h => hlc h.symm
  have hdl : d ≠ left := fun h => hld h.symm
  have hdc : d ≠ count := fun h => hcd h.symm
  by_cases h1 : C = 1
  · subst h1
    refine ⟨_, BigK.ite_ne_true hl hz (by omega)
      (BigK.seq (Big.op _ _ ?_) (BigK.seq (Big.op _ _ ?_)
        (BigK.seq (Big.ite_eq_true (m := 0) (n := 0) ?_ ?_ rfl (Big.op _ _ ?_))
          (BigK.again _ ?_)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [exec, State.next, setReg, tick, hs, hl, hc, hd, hz, hlc, hld, hlz, hcd, hcz,
      hzl, hzc, hcl, hdl, hdc]
    all_goals (try intro r h1 h2; simp [h1, h2])
    all_goals omega
  · refine ⟨_, BigK.ite_ne_true hl hz (by omega)
      (BigK.seq (Big.op _ _ ?_) (BigK.seq (Big.op _ _ ?_)
        (BigK.seq (Big.ite_eq_false (m := (C : Int) - 1) (n := 0) ?_ ?_ (by omega)
          (Big.skip _)) (BigK.again _ ?_)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [exec, State.next, setReg, tick, hs, hl, hc, hd, hz, hlc, hld, hlz, hcd, hcz,
      hzl, hzc, hcl, hdl, hdc, h1]
    all_goals (try intro r h1 h2; simp [h1, h2])
    all_goals omega

/-- `count-down` from `left = L` and `count = C`, with `1 ≤ C ≤ D`: it runs `L`
rounds, leaves 0 in `left` and `D - (D - C + L) % D` in `count`, and takes
`6 L + 1` steps. Only `left` and `count` change. -/
theorem countDown_spec {left count d zero : Reg} (hr : CountRegs left count d zero) (D : Nat) :
    ∀ (L C : Nat) (s : State), 1 ≤ C → C ≤ D → s.status = .running →
      s.regs left = .num (L : Int) → s.regs count = .num (C : Int) →
      s.regs d = .num (D : Int) → s.regs zero = .num 0 →
      ∃ t, Big (countDown left count d zero) s t ∧ t.status = .running ∧ t.heap = s.heap ∧
        t.regs left = .num 0 ∧ t.regs count = .num ((D - (D - C + L) % D : Nat) : Int) ∧
        (∀ r, r ≠ left → r ≠ count → t.regs r = s.regs r) ∧ t.steps = s.steps + 6 * L + 1 := by
  intro L
  induction L with
  | zero =>
    intro C s hC hCD hs hl hc hd hz
    refine ⟨tick s 1, Big.fix_done (Big.ite_ne_false hl hz rfl (Big.skip _)), by simp [hs],
      rfl, by simpa using hl, ?_, fun r _ _ => rfl, by simp⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    simpa [show D - (D - C) = C by omega] using hc
  | succ L ih =>
    intro C s hC hCD hs hl hc hd hz
    obtain ⟨u, hu, hus, huh, hul, huc, huf, hut⟩ := countDown_round hr L C D hC s hs hl hc hd hz
    have hdc : d ≠ count := fun h => hr.cd h.symm
    have hdl : d ≠ left := fun h => hr.ld h.symm
    have hzc : zero ≠ count := fun h => hr.cz h.symm
    have hzl : zero ≠ left := fun h => hr.lz h.symm
    obtain ⟨t, ht, hts, hth, htl, htc, htf, htt⟩ :=
      ih (if C = 1 then D else C - 1) u (by split <;> omega) (by split <;> omega) hus hul huc
        (by rw [huf d hdl hdc, hd]) (by rw [huf zero hzl hzc, hz])
    refine ⟨t, Big.fix_again hu ht, hts, by rw [hth, huh], htl, ?_,
      fun r h1 h2 => by rw [htf r h1 h2, huf r h1 h2], by omega⟩
    rw [htc]
    by_cases h1 : C = 1
    · subst h1; rw [mod_wrap D L (by omega)]; simp
    · simp only [h1, ite_false]; rw [show D - (C - 1) + L = D - C + (L + 1) by omega]

/-! ## `try-divisors` -/

/-- A register holds the answer to the question `q`: 1 if `q` holds, 0 if not. -/
def Says (q : Prop) (v : Val) : Prop := (q ∧ v = .num 1) ∨ (¬ q ∧ v = .num 0)

/-- `try-divisors`, on the registers that hold `n`, `d`, `left`, `count`, `zero`
and `answer`. -/
def tryDivisors (n d left count zero ans : Reg) : Stmt :=
  .fix (.ite (.eq d n) (.op (.const ans 1))
    (Stmt.block [.op (.copy left n), .op (.copy count d), countDown left count d zero,
      .ite (.ne count d) (Stmt.block [.op (.inc d), .again]) .skip]))

/-- The six registers of `try-divisors` are all different. -/
structure TryRegs (n d left count zero ans : Reg) : Prop where
  nd : n ≠ d
  nl : n ≠ left
  nc : n ≠ count
  nz : n ≠ zero
  na : n ≠ ans
  dl : d ≠ left
  dc : d ≠ count
  dz : d ≠ zero
  da : d ≠ ans
  lc : left ≠ count
  lz : left ≠ zero
  la : left ≠ ans
  cz : count ≠ zero
  ca : count ≠ ans
  za : zero ≠ ans

/-- `try-divisors` from `d = D`, where `2 ≤ D ≤ N` and no number from 2 to
`D - 1` divides `N`: it leaves in `answer` (which starts at 0) whether `N` is
prime. Each `d` tried costs `6 N + 7` steps, so with `k = N - D` it takes at most
`k (6 N + 7) + 2` steps. Only `d`, `left`, `count` and `answer` change. -/
theorem tryDivisors_spec {n d left count zero ans : Reg} (hr : TryRegs n d left count zero ans)
    (N : Nat) :
    ∀ (k D : Nat) (s : State), D + k = N → 2 ≤ D → (∀ e, 2 ≤ e → e < D → ¬ e ∣ N) →
      s.status = .running → s.regs n = .num (N : Int) → s.regs d = .num (D : Int) →
      s.regs zero = .num 0 → s.regs ans = .num 0 →
      ∃ t, Big (tryDivisors n d left count zero ans) s t ∧ t.status = .running ∧
        t.heap = s.heap ∧ Says (IsPrime N) (t.regs ans) ∧
        (∀ r, r ≠ d → r ≠ left → r ≠ count → r ≠ ans → t.regs r = s.regs r) ∧
        t.steps ≤ s.steps + k * (6 * N + 7) + 2 := by
  obtain ⟨hnd, hnl, hnc, hnz, hna, hdl, hdc, hdz, hda, hlc, hlz, hla, hcz, hca, hza⟩ := hr
  have hdn : d ≠ n := fun h => hnd h.symm
  have hln : left ≠ n := fun h => hnl h.symm
  have hcn : count ≠ n := fun h => hnc h.symm
  have hzn : zero ≠ n := fun h => hnz h.symm
  have han : ans ≠ n := fun h => hna h.symm
  have hld : left ≠ d := fun h => hdl h.symm
  have hcd : count ≠ d := fun h => hdc h.symm
  have hzd : zero ≠ d := fun h => hdz h.symm
  have had : ans ≠ d := fun h => hda h.symm
  have hcl : count ≠ left := fun h => hlc h.symm
  have hzl : zero ≠ left := fun h => hlz h.symm
  have hal : ans ≠ left := fun h => hla h.symm
  have hzc : zero ≠ count := fun h => hcz h.symm
  have hac : ans ≠ count := fun h => hca h.symm
  have haz : ans ≠ zero := fun h => hza h.symm
  intro k
  induction k with
  | zero =>
    intro D s hDk hD2 hno hs hn hd hz ha
    have hDN : D = N := by omega
    subst hDN
    refine ⟨_, Big.fix_done (Big.ite_eq_true hd hn rfl (Big.op _ _ ?_)), ?_, ?_, ?_, ?_, ?_⟩
    · simp [exec, State.next, hs]
    · simp [exec, State.next, hs]
    · simp [exec, State.next]
    · left; exact ⟨isPrime_of_none hD2 hno, by simp [exec, State.next, setReg]⟩
    · intro r _ _ _ h4; simp [exec, State.next, setReg, h4]
    · simp [exec, State.next]
  | succ k ih =>
    intro D s hDk hD2 hno hs hn hd hz ha
    have hD1 : 1 ≤ D := by omega
    -- `left := n` and `count := d`
    let s3 := exec (Op.copy count d).instr (exec (Op.copy left n).instr (tick s 1))
    have h12 : Big (Stmt.block [.op (.copy left n), .op (.copy count d)]) (tick s 1) s3 :=
      Big.block_cons (Big.op _ _ (by simp [exec, State.next, hs]))
        (Big.block_cons (Big.op _ _ (by simp [exec, State.next, hs])) (Big.skip _))
    have f3 : ∀ r, r ≠ left → r ≠ count → s3.regs r = s.regs r := by
      intro r h1 h2; simp [s3, exec, State.next, setReg, h1, h2]
    obtain ⟨t3, ht3, ht3s, ht3h, ht3l, ht3c, ht3f, ht3t⟩ :=
      countDown_spec ⟨hlc, hld, hlz, hcd, hcz⟩ D N D s3 hD1 (Nat.le_refl D)
        (by simp [s3, exec, State.next, hs])
        (by simp [s3, exec, State.next, setReg, hn, hcl, hln, hlc])
        (by simp [s3, exec, State.next, setReg, hd, hdl])
        (by rw [f3 d hdl hdc, hd]) (by rw [f3 zero hzl hzc, hz])
    rw [Nat.sub_self, Nat.zero_add] at ht3c
    have f3' : ∀ r, r ≠ left → r ≠ count → t3.regs r = s.regs r := by
      intro r h1 h2; rw [ht3f r h1 h2, f3 r h1 h2]
    have ht3d : t3.regs d = .num (D : Int) := by rw [f3' d hdl hdc, hd]
    have hs3t : s3.steps = s.steps + 3 := by simp [s3, exec, State.next, tick]; try omega
    have hs3h : s3.heap = s.heap := by simp [s3, exec, State.next]
    by_cases hdiv : N % D = 0
    · -- `D` divides `N`: stop, `N` is not prime
      have hc : t3.regs count = .num (D : Int) := by rw [ht3c, hdiv, Nat.sub_zero]
      have hbody := BigK.block_snoc (l := [_, _, _]) (Big.block_append h12
        (Big.block_cons ht3 (Big.skip _)))
        (BigK.ite_ne_false (t := Stmt.block [.op (.inc d), .again]) hc ht3d rfl (Big.skip _))
      refine ⟨_, Big.fix_done (Big.ite_eq_false hd hn (by omega) hbody), ?_, ?_, ?_, ?_, ?_⟩
      · simpa using ht3s
      · simp [ht3h, hs3h]
      · right
        refine ⟨not_isPrime_of_dvd hD2 (by omega) (Nat.dvd_of_mod_eq_zero hdiv), ?_⟩
        simp [f3' ans hal hac, ha]
      · intro r h1 h2 h3 h4; simp [f3' r h2 h3]
      · simp; rw [ht3t, hs3t]
        have : 6 * N + 7 ≤ (k + 1) * (6 * N + 7) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    · -- `D` does not divide `N`: try `D + 1`
      have hc : t3.regs count = .num ((D - N % D : Nat) : Int) := ht3c
      have hlt : N % D < D := Nat.mod_lt _ (by omega)
      let s5 := exec (Op.inc d).instr (tick t3 1)
      have hinc : BigK (Stmt.block [.op (.inc d), .again]) (tick t3 1) (tick s5 1) true :=
        BigK.seq (Big.op _ _ (by simp [exec, State.next, ht3s, ht3d]))
          (BigK.again _ (by simp [s5, exec, State.next, ht3s, ht3d]))
      have hbody := BigK.block_snoc (l := [_, _, _]) (Big.block_append h12
        (Big.block_cons ht3 (Big.skip _)))
        (BigK.ite_ne_true (e := Stmt.skip) hc ht3d (by omega) hinc)
      have hstep := BigK.ite_eq_false (t := Stmt.op (.const ans 1)) hd hn (by omega) hbody
      simp only [past_true] at hstep
      have f5 : ∀ r, r ≠ d → r ≠ left → r ≠ count → (tick s5 1).regs r = s.regs r := by
        intro r h1 h2 h3; simp [s5, exec, State.next, setReg, ht3d, h1, f3' r h2 h3]
      obtain ⟨t, ht, hts, hth, hta, htf, htt⟩ := ih (D + 1) (tick s5 1) (by omega) (by omega)
        (by
          intro e he1 he2 hdvd
          by_cases heD : e = D
          · subst heD; exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hno e he1 (by omega) hdvd)
        (by simp [s5, exec, State.next, ht3s, ht3d])
        (by rw [f5 n hnd hnl hnc, hn])
        (by simp [s5, exec, State.next, setReg, ht3d]; try omega)
        (by rw [f5 zero hzd hzl hzc, hz])
        (by rw [f5 ans had hal hac, ha])
      refine ⟨t, Big.fix_again hstep ht, hts, ?_, hta, ?_, ?_⟩
      · rw [hth]; simp [s5, exec, State.next, ht3s, ht3d, ht3h, hs3h]
      · intro r h1 h2 h3 h4; rw [htf r h1 h2 h3 h4, f5 r h1 h2 h3]
      · have : (tick s5 1).steps = s.steps + 6 * N + 7 := by
          simp [s5, exec, State.next, ht3d, tick]; rw [ht3t, hs3t]; omega
        rw [this] at htt
        rw [Nat.add_mul, Nat.one_mul]
        omega

end BetterBound.Problems.Prime
