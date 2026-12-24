import BetterBound.Encoding
import BetterBound.Problems.Prime.Count
import BetterBound.Problems.Goldbach.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `goldbach`

The input is an even number n of at least 4. The program tries p = 2, 3, ...,
n - 2 in turn, with q = n - p alongside, and stops at the first p where both p
and q are prime: it returns that p. If no p works, it returns 0. Primes are
tested by the trial division of the `prime` problem's reference program: try
every d from 2 up, and test whether d divides the number by counting. It does
not skip even p and does not stop at n / 2, so its work grows like n cubed.
This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `n`, the input; 1 `p`; 2 `q`; 3 `x`, the number
`test-prime` tests; 4 `d`; 5 `left`; 6 `count`; 7 `zero`; 8 `one`;
9 `is-prime`, its answer; 10 `answer`. `count-down` and `try-divisors`, and
their proofs, are in `Prime/Count.lean`.
-/

namespace BetterBound.Problems.Goldbach

open BetterBound BetterBound.Lang BetterBound.Scheme BetterBound.Problems.Prime

/-! ## Arithmetic facts -/

/-- A sum of two primes has a split whose first part is from 2 to `n - 2`. -/
theorem sumOfTwoPrimes_iff (N : Nat) :
    SumOfTwoPrimes N ↔ ∃ p, 2 ≤ p ∧ p + 2 ≤ N ∧ IsPrime p ∧ IsPrime (N - p) := by
  constructor
  · rintro ⟨p, hpN, hp, hq⟩
    have := hp.1; have := hq.1
    exact ⟨p, hp.1, by omega, hp, hq⟩
  · rintro ⟨p, h2, hN, hp, hq⟩
    exact ⟨p, by omega, hp, hq⟩

/-- `x (6 x + 7)` grows with `x`. -/
theorem cost_mono {x y : Nat} (h : x ≤ y) : x * (6 * x + 7) ≤ y * (6 * y + 7) :=
  Nat.mul_le_mul h (by omega)

/-- The most one round of `try-pairs` costs when the numbers are at most `N`. -/
def pairCost (N : Nat) : Nat := 2 * (N * (6 * N + 7)) + 20

/-- What the program answers for `n`: a prime `p` that splits `n`, or 0 when no
prime does. -/
def Found (N A : Nat) : Prop := Split N A ∨ (¬ SumOfTwoPrimes N ∧ A = 0)

/-! ## The program -/

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (goldbach n)
  (define p 2)
  (define q (- n 2))
  (define x 0)
  (define d 0)
  (define left 0)
  (define count 0)
  (define zero 0)
  (define one 1)
  (define is-prime 0)
  (define answer 0)
  ; count left down to 0, and count down from d alongside, starting again at d
  ; whenever it reaches 0: count is back at d exactly when d divides left
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count d))
          (count-down))))
  ; try d, d + 1, ... up to x - 1, and stop at the first that divides x
  (define (try-divisors)
    (if (= d x)
        (set! is-prime 1)
        (begin
          (set! left x)
          (set! count d)
          (count-down)
          (if (not (= count d))
              (begin
                (set! d (+ d 1))
                (try-divisors))))))
  ; is-prime := 1 if x is prime, 0 if not; x is 2 or more
  (define (test-prime)
    (set! is-prime 0)
    (set! d 2)
    (try-divisors))
  ; try p, p + 1, ... with q = n - p, and stop at the first pair of primes;
  ; if q reaches 1 there is none, and the answer stays 0
  (define (try-pairs)
    (if (not (= q one))
        (begin
          (set! x p)
          (test-prime)
          (if (= is-prime one)
              (begin
                (set! x q)
                (test-prime)))
          (if (= is-prime one)
              (set! answer p)
              (begin
                (set! p (+ p 1))
                (set! q (- q 1))
                (try-pairs))))))
  (try-pairs)
  answer)"

/-! ## What it translates to -/

/-- `test-prime`. -/
def testPrime : Stmt :=
  Stmt.block [.op (.const 9 0), .op (.const 4 2), tryDivisors 3 4 5 6 7 9]

/-- The test of one pair: `x := p`, test it, and if it is prime, test `q` too. -/
def testPair : List Stmt :=
  [.op (.copy 3 1), testPrime, .ite (.eq 9 8) (.seq (.op (.copy 3 2)) testPrime) .skip]

/-- `try-pairs`. -/
def tryPairs : Stmt := .fix (.ite (.ne 2 8)
  (Stmt.block (testPair ++
    [.ite (.eq 9 8) (.op (.copy 10 1)) (Stmt.block [.op (.inc 1), .op (.dec 2), .again])]))
  .skip)

/-- The program's ten definitions. -/
def defs : List Stmt := [.op (.const 1 2), .seq (.op (.copy 2 0)) (Stmt.rep 2 (.op (.dec 2))),
  .op (.const 3 0), .op (.const 4 0), .op (.const 5 0), .op (.const 6 0), .op (.const 7 0),
  .op (.const 8 1), .op (.const 9 0), .op (.const 10 0)]

theorem reference_main :
    reference.main = .seq (Stmt.block (defs ++ [tryPairs])) (.op (.copy 0 10)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## The registers -/

/-- What the program keeps in its registers between the procedures: `n`, `p`,
`q`, `zero`, `one` and `answer`, which is 0 until a split is found. -/
structure Is (N P Q : Nat) (s : State) : Prop where
  status : s.status = .running
  r0 : s.regs 0 = .num (N : Int)
  r1 : s.regs 1 = .num (P : Int)
  r2 : s.regs 2 = .num (Q : Int)
  r7 : s.regs 7 = .num 0
  r8 : s.regs 8 = .num 1
  r10 : s.regs 10 = .num 0

/-- `Is` holds on in a state that changes only the registers of `test-prime`. -/
theorem Is.frame {N P Q : Nat} {s t : State} (h : Is N P Q s)
    (ht : t.status = .running)
    (hf : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 9 → t.regs r = s.regs r) :
    Is N P Q t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨ht, by rw [hf 0 (by decide) (by decide) (by decide) (by decide) (by decide), h2],
    by rw [hf 1 (by decide) (by decide) (by decide) (by decide) (by decide), h3],
    by rw [hf 2 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
    by rw [hf 7 (by decide) (by decide) (by decide) (by decide) (by decide), h5],
    by rw [hf 8 (by decide) (by decide) (by decide) (by decide) (by decide), h6],
    by rw [hf 10 (by decide) (by decide) (by decide) (by decide) (by decide), h7]⟩

theorem Is.tick {N P Q : Nat} {s : State} (h : Is N P Q s) (k : Nat) :
    Is N P Q (Lang.tick s k) :=
  h.frame (by simpa using h.status) (fun _ _ _ _ _ _ => rfl)

/-! ## `test-prime` -/

/-- `test-prime` on `x = X`, for `X` 2 or more: `is-prime` says whether `X` is
prime, in at most `X (6 X + 7) + 4` steps. Only `d`, `left`, `count` and
`is-prime` change. -/
theorem testPrime_spec (X : Nat) (hX : 2 ≤ X) (s : State) (hs : s.status = .running)
    (hx : s.regs 3 = .num (X : Int)) (hz : s.regs 7 = .num 0) :
    ∃ t, Big testPrime s t ∧ t.status = .running ∧ Says (IsPrime X) (t.regs 9) ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 9 → t.regs r = s.regs r) ∧
      t.steps ≤ s.steps + X * (6 * X + 7) + 4 := by
  let s2 := exec (Op.const 4 2).instr (exec (Op.const 9 0).instr s)
  obtain ⟨t, ht, hts, -, hta, htf, htt⟩ := tryDivisors_spec (n := 3) (d := 4) (left := 5)
    (count := 6) (zero := 7) (ans := 9) ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩ X (X - 2) 2 s2 (by omega) (by omega)
    (fun e h1 h2 => by omega) (by simp [s2, exec, State.next, hs])
    (by simp [s2, exec, State.next, setReg, hx]) (by simp [s2, exec, State.next, setReg])
    (by simp [s2, exec, State.next, setReg, hz]) (by simp [s2, exec, State.next, setReg])
  refine ⟨t, Big.block_cons (Big.op _ _ (by simp [exec, State.next, hs]))
    (Big.block_cons (Big.op _ _ (by simp [exec, State.next, hs])) (Big.block_cons ht
      (Big.skip _))), hts, hta, ?_, ?_⟩
  · intro r h1 h2 h3 h4
    rw [htf r h1 h2 h3 h4]; simp [s2, exec, State.next, setReg, h1, h4]
  · have : s2.steps = s.steps + 2 := by simp [s2, exec, State.next] <;> omega
    have hle : (X - 2) * (6 * X + 7) ≤ X * (6 * X + 7) :=
      Nat.mul_le_mul (Nat.sub_le X 2) (Nat.le_refl _)
    omega

/-! ## `try-pairs` -/

/-- Testing the pair `P`, `Q`: `is-prime` ends up saying whether both are prime. -/
theorem testPair_spec (N P Q : Nat) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hPN : P ≤ N) (hQN : Q ≤ N)
    (u : State) (hu : Is N P Q u) :
    ∃ v, Big (Stmt.block testPair) u v ∧ Is N P Q v ∧
      Says (IsPrime P ∧ IsPrime Q) (v.regs 9) ∧
      v.steps ≤ u.steps + 2 * (N * (6 * N + 7)) + 12 := by
  let u1 := exec (Op.copy 3 1).instr u
  have hu1 : u1.regs 3 = .num (P : Int) := by simp [u1, exec, State.next, setReg, hu.r1]
  obtain ⟨v1, hv1, hv1s, hv1a, hv1f, hv1t⟩ := testPrime_spec P hP u1
    (by simp [u1, exec, State.next, hu.status]) hu1
    (by simp [u1, exec, State.next, setReg, hu.r7])
  have hI1 : Is N P Q v1 := hu.frame hv1s (fun r h3 h4 h5 h6 h9 => by
    rw [hv1f r h4 h5 h6 h9]; simp [u1, exec, State.next, setReg, h3])
  have hu1t : u1.steps = u.steps + 1 := by simp [u1, exec, State.next]
  have hPc := cost_mono hPN
  have hQc := cost_mono hQN
  rcases hv1a with ⟨hp, h1⟩ | ⟨hp, h0⟩
  · -- `P` is prime: test `Q`
    let u2 := exec (Op.copy 3 2).instr (Lang.tick v1 1)
    obtain ⟨v, hv, hvs, hva, hvf, hvt⟩ := testPrime_spec Q hQ u2
      (by simp [u2, exec, State.next, hv1s]) (by simp [u2, exec, State.next, setReg, hI1.r2])
      (by simp [u2, exec, State.next, setReg, hI1.r7])
    refine ⟨v, Big.block_cons (Big.op _ _ (by simp [exec, State.next, hu.status]))
      (Big.block_cons hv1 (Big.block_cons (Big.ite_eq_true (m := 1) (n := 1) h1 hI1.r8 rfl
        (Big.seq (Big.op _ _ (by simp [exec, State.next, hv1s])) hv)) (Big.skip _))), ?_, ?_, ?_⟩
    · exact hI1.frame hvs (fun r h3 h4 h5 h6 h9 => by
        rw [hvf r h4 h5 h6 h9]; simp [u2, exec, State.next, setReg, h3])
    · rcases hva with ⟨hq, h1'⟩ | ⟨hq, h0'⟩
      · exact Or.inl ⟨⟨hp, hq⟩, h1'⟩
      · exact Or.inr ⟨fun h => hq h.2, h0'⟩
    · have : u2.steps = v1.steps + 2 := by simp [u2, exec, State.next] <;> omega
      omega
  · -- `P` is not prime
    refine ⟨_, Big.block_cons (Big.op _ _ (by simp [exec, State.next, hu.status]))
      (Big.block_cons hv1 (Big.block_cons (Big.ite_eq_false (m := 0) (n := 1) h0 hI1.r8
        (by decide) (Big.skip _)) (Big.skip _))), (hI1.tick 1).tick 1, ?_, ?_⟩
    · exact Or.inr ⟨fun h => hp h.1, by simpa using h0⟩
    · simp; omega

/-- `try-pairs` from `p = P` and `q = k + 1`, with `P + q = N`, when no `p`
below `P` splits `N`: `answer` ends up holding the first `p` that splits `N`, or
0 if none does, in at most `k + 1` rounds of `pairCost N` steps. -/
theorem pairs_spec (N : Nat) :
    ∀ (k P : Nat) (s : State), P + (k + 1) = N → 2 ≤ P →
      (∀ p, 2 ≤ p → p < P → ¬ (IsPrime p ∧ IsPrime (N - p))) → Is N P (k + 1) s →
      ∃ (t : State) (A : Nat), Big tryPairs s t ∧ t.status = .running ∧
        t.regs 10 = .num (A : Int) ∧ Found N A ∧
        t.steps ≤ s.steps + (k + 1) * pairCost N := by
  intro k
  induction k with
  | zero =>
    intro P s hPN hP2 hno hs
    refine ⟨_, 0, Big.fix_done (Big.ite_ne_false hs.r2 hs.r8 rfl (Big.skip _)),
      by simpa using hs.status, by simpa using hs.r10, ?_, ?_⟩
    · right
      refine ⟨fun h => ?_, rfl⟩
      obtain ⟨p, hp2, hpN, hp, hq⟩ := (sumOfTwoPrimes_iff N).1 h
      exact hno p hp2 (by omega) ⟨hp, hq⟩
    · simp [pairCost]
  | succ k ih =>
    intro P s hPN hP2 hno hs
    obtain ⟨v, hv, hvI, hva, hvt⟩ := testPair_spec N P (k + 2) hP2 (by omega) (by omega)
      (by omega) (Lang.tick s 1) (hs.tick 1)
    have hne : ((k + 1 + 1 : Nat) : Int) ≠ 1 := by omega
    rcases hva with ⟨hpq, h1⟩ | ⟨hpq, h0⟩
    · -- a pair of primes: `answer := p` and stop
      have hbody := BigK.block_snoc hv (Big.ite_eq_true (m := 1) (n := 1)
        (e := Stmt.block [.op (.inc 1), .op (.dec 2), .again]) h1 hvI.r8 rfl
        (Big.op (Op.copy 10 1) _ (by simp [exec, State.next, hvI.status])))
      refine ⟨_, P, Big.fix_done (Big.ite_ne_true hs.r2 hs.r8 hne hbody), ?_, ?_,
        Or.inl ⟨by omega, hpq.1, by rw [show N - P = k + 2 by omega]; exact hpq.2⟩, ?_⟩
      · simp [exec, State.next, hvI.status]
      · simp [exec, State.next, setReg, hvI.r1]
      · simp [exec, State.next] at hvt ⊢
        unfold pairCost
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.zero_le ((k + 1) * (2 * (N * (6 * N + 7)) + 20))
        omega
    · -- not both prime: try the next `p`
      let w := Lang.tick (exec (Op.dec 2).instr (exec (Op.inc 1).instr (Lang.tick v 1))) 1
      have hinc : BigK (Stmt.block [.op (.inc 1), .op (.dec 2), .again]) (Lang.tick v 1) w true :=
        BigK.seq (Big.op _ _ (by simp [exec, State.next, hvI.status, hvI.r1]))
          (BigK.seq (Big.op _ _ (by simp [exec, State.next, setReg, hvI.status, hvI.r1, hvI.r2]))
            (BigK.again _ (by simp [exec, State.next, setReg, hvI.status, hvI.r1, hvI.r2])))
      have hbody := BigK.block_snoc hv (BigK.ite_eq_false (m := 0) (n := 1)
        (t := Stmt.op (.copy 10 1)) h0 hvI.r8 (by decide) hinc)
      have hstep := BigK.ite_ne_true (e := Stmt.skip) hs.r2 hs.r8 hne hbody
      simp only [past_true] at hstep
      have hwI : Is N (P + 1) (k + 1) w := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hvI
        constructor <;> simp [w, exec, State.next, setReg, tick, g1, g2, g3, g4, g5, g6, g7]
          <;> omega
      obtain ⟨t, A, ht, hts, htA, hf, htt⟩ := ih (P + 1) w (by omega) (by omega)
        (fun p h2 hp hpr => by
          by_cases hpP : p = P
          · subst hpP; exact hpq ⟨hpr.1, by rw [show k + 2 = N - p by omega]; exact hpr.2⟩
          · exact hno p h2 (by omega) hpr)
        hwI
      refine ⟨t, A, Big.fix_again hstep ht, hts, htA, hf, ?_⟩
      have : w.steps = v.steps + 4 := by
        simp [w, exec, State.next, setReg, hvI.r1, hvI.r2] <;> omega
      simp at hvt
      unfold pairCost at htt ⊢
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      omega

/-! ## The whole program -/

/-- Solve `Big c s ?t` for straight-line `c`. -/
local macro "big_auto" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp [Op.instr, exec, State.next, setReg, init, numInit, State.init, numRegs])
  | apply Big.block_cons
  | apply Big.seq))

/-- The definitions set up the registers in 12 steps: `p` is 2 and `q` is
`n - 2`. -/
theorem defs_run (x : Nat) :
    ∃ u, Big (Stmt.block defs) (init x) u ∧ Is (2 * x + 4) 2 (2 * x + 1 + 1) u ∧
      u.steps = 12 := by
  refine ⟨?u, ?big, ?is, ?st⟩
  case big => simp only [defs, Stmt.rep]; big_auto
  case is =>
    constructor <;> simp [exec, State.next, setReg, init, numInit, State.init, numRegs] <;> omega
  case st => simp [exec, State.next, setReg, init, numInit, State.init, numRegs]

/-- The reference program answers every input `x` in at most
`12 n³ + 14 n² + 20 n + 14` steps, where `n = 2 x + 4`. -/
theorem reference_spec (x : Nat) :
    ∃ f, (run reference.code f (init x)).status = .halted ∧
      (run reference.code f (init x)).steps ≤
        12 * (2 * x + 4) ^ 3 + 14 * (2 * x + 4) ^ 2 + 20 * (2 * x + 4) ^ 1 +
          14 * (2 * x + 4) ^ 0 ∧
      Correct x (run reference.code f (init x)) := by
  obtain ⟨u, hu, huI, hut⟩ := defs_run x
  obtain ⟨t, A, ht, hts, htA, hfA, htt⟩ := pairs_spec (2 * x + 4) (2 * x + 1) 2 u (by omega)
    (by omega) (fun p h2 hp => by omega) huI
  have hbig : Big reference.main (init x) (exec (Op.copy 0 10).instr t) := by
    rw [reference_main]
    exact Big.seq (Big.block_append hu (Big.block_cons ht (Big.skip _)))
      (Big.op _ _ (by simp [exec, State.next, hts]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hbig rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have h1 : (exec (Op.copy 0 10).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    have h2 : (2 * x + 1 + 1) * pairCost (2 * x + 4) ≤ (2 * x + 4) * pairCost (2 * x + 4) :=
      Nat.mul_le_mul (by omega) (Nat.le_refl _)
    have h3 : (2 * x + 4) * pairCost (2 * x + 4) =
        12 * (2 * x + 4) ^ 3 + 14 * (2 * x + 4) ^ 2 + 20 * (2 * x + 4) := by
      unfold pairCost; grind
    rw [h1]
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one]
    omega
  · have hr : (exec (Op.copy 0 10).instr t).regs 0 = t.regs 10 := by
      simp [exec, State.next, setReg]
    unfold Correct
    rw [hfr, hr, htA]
    rcases hfA with h | ⟨h, rfl⟩
    · exact Or.inl ⟨A, h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

end BetterBound.Problems.Goldbach
