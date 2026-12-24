import BetterBound.Encoding
import BetterBound.Problems.Prime.Count
import BetterBound.Problems.Goldbach.Task

set_option linter.unusedSimpArgs false

/-!
# The reference program for `goldbach`

It checks every even number n from 4 up to m in turn. For each, it tries
p = 2, 3, ..., n - 2, with q = n - p alongside, and stops at the first p where
both p and q are prime. Primes are tested by the trial division of the `prime`
problem's reference program: try every d from 2 up, and test whether d divides
the number by counting. If some n has no such p, the answer is 0 and it stops;
if every n has one, the answer is 1. Its work grows like m to the fourth power.
This file uses only Lean's core library.

The proofs reason about the statement the program translates to
(`Scheme.Program.main`), where each variable is a register numbered in the order
the program names it: 0 `m`, the input; 1 `stop-a` (m + 1) and 2 `stop-b`
(m + 2), where the even numbers stop; 3 `n`; 4 `p`; 5 `q`; 6 `x`, the number
`test-prime` tests; 7 `d`; 8 `left`; 9 `count`; 10 `zero`; 11 `one`;
12 `is-prime`, its answer; 13 `answer`. `count-down` and `try-divisors`, and
their proofs, are in `Prime/Count.lean`.
-/

namespace BetterBound.Problems.Goldbach

open BetterBound BetterBound.Lang BetterBound.Scheme BetterBound.Problems.Prime

/-! ## The program -/

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (goldbach m)
  (define stop-a (+ m 1))
  (define stop-b (+ m 2))
  (define n 4)
  (define p 0)
  (define q 0)
  (define x 0)
  (define d 0)
  (define left 0)
  (define count 0)
  (define zero 0)
  (define one 1)
  (define is-prime 0)
  (define answer 1)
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
  ; if q reaches 1 there is none, and the answer is 0
  (define (try-pairs)
    (if (= q one)
        (set! answer 0)
        (begin
          (set! x p)
          (test-prime)
          (if (= is-prime one)
              (begin
                (set! x q)
                (test-prime)))
          (if (not (= is-prime one))
              (begin
                (set! p (+ p 1))
                (set! q (- q 1))
                (try-pairs))))))
  ; check n, n + 2, ... up to m, and stop at the first that is not a sum of
  ; two primes
  (define (try-evens)
    (if (not (= n stop-a))
        (if (not (= n stop-b))
            (begin
              (set! p 2)
              (set! q (- n 2))
              (try-pairs)
              (if (= answer one)
                  (begin
                    (set! n (+ n 2))
                    (try-evens)))))))
  (if (not (= m zero))
      (if (not (= m one))
          (try-evens)))
  answer)"

/-! ## What it translates to -/

/-- `test-prime`. -/
def testPrime : Stmt :=
  Stmt.block [.op (.const 12 0), .op (.const 7 2), tryDivisors 6 7 8 9 10 12]

/-- The test of one pair: `x := p`, test it, and if it is prime, test `q` too. -/
def testPair : List Stmt :=
  [.op (.copy 6 4), testPrime, .ite (.eq 12 11) (.seq (.op (.copy 6 5)) testPrime) .skip]

/-- `try-pairs`. -/
def tryPairs : Stmt := .fix (.ite (.eq 5 11) (.op (.const 13 0))
  (Stmt.block (testPair ++
    [.ite (.ne 12 11) (Stmt.block [.op (.inc 4), .op (.dec 5), .again]) .skip])))

/-- The start of a round of `try-evens`: `p := 2` and `q := n - 2`. -/
def startPairs : List Stmt := [.op (.const 4 2), .seq (.op (.copy 5 3)) (Stmt.rep 2 (.op (.dec 5)))]

/-- `try-evens`. -/
def tryEvens : Stmt := .fix (.ite (.ne 3 1) (.ite (.ne 3 2)
  (Stmt.block (startPairs ++ [tryPairs,
    .ite (.eq 13 11) (Stmt.block [Stmt.rep 2 (.op (.inc 3)), .again]) .skip])) .skip) .skip)

/-- The program's thirteen definitions. -/
def defs : List Stmt := [.seq (.op (.copy 1 0)) (.op (.inc 1)),
  .seq (.op (.copy 2 0)) (Stmt.rep 2 (.op (.inc 2))), .op (.const 3 4), .op (.const 4 0),
  .op (.const 5 0), .op (.const 6 0), .op (.const 7 0), .op (.const 8 0), .op (.const 9 0),
  .op (.const 10 0), .op (.const 11 1), .op (.const 12 0), .op (.const 13 1)]

/-- The body: check the even numbers unless `m` is 0 or 1. -/
def body : Stmt := .ite (.ne 0 10) (.ite (.ne 0 11) tryEvens .skip) .skip

theorem reference_main :
    reference.main = .seq (Stmt.block (defs ++ [body])) (.op (.copy 0 13)) := by
  decide +kernel

theorem reference_valid : reference.valid = true := by decide +kernel

theorem reference_size : reference.code.byteSize ≤ 10240 := by decide +kernel

/-! ## Arithmetic facts -/

/-- A sum of two primes has a pair whose first part is from 2 to `n - 2`. -/
theorem sumOfTwoPrimes_iff (N : Nat) :
    SumOfTwoPrimes N ↔ ∃ p, 2 ≤ p ∧ p + 2 ≤ N ∧ IsPrime p ∧ IsPrime (N - p) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    have := hp.1; have := hq.1
    exact ⟨p, hp.1, by omega, hp, by rw [show N - p = q by omega]; exact hq⟩
  · rintro ⟨p, h2, hN, hp, hq⟩
    exact ⟨p, N - p, hp, hq, by omega⟩

/-- `x (6 x + 7)` grows with `x`. -/
theorem cost_mono {x y : Nat} (h : x ≤ y) : x * (6 * x + 7) ≤ y * (6 * y + 7) :=
  Nat.mul_le_mul h (by omega)

/-- The most one round of `try-pairs` costs when the numbers are at most `N`. -/
def pairCost (N : Nat) : Nat := 2 * (N * (6 * N + 7)) + 20

/-- The most one round of `try-evens` costs when the numbers are at most `M`. -/
def evenCost (M : Nat) : Nat := M * pairCost M + 10

theorem pairCost_mono {x y : Nat} (h : x ≤ y) : pairCost x ≤ pairCost y := by
  have := cost_mono h
  unfold pairCost; omega

/-- A yes-or-no answer held as the number 1 or 0. -/
def Bit (q : Prop) (a : Nat) : Prop := (q ∧ a = 1) ∨ (¬ q ∧ a = 0)

/-! ## The registers -/

/-- What the program keeps in its registers between the procedures: `m`, the two
places to stop, `n`, `p`, `q`, `zero`, `one` and `answer`. -/
structure Is (M N P Q A : Nat) (s : State) : Prop where
  status : s.status = .running
  r0 : s.regs 0 = .num (M : Int)
  r1 : s.regs 1 = .num ((M + 1 : Nat) : Int)
  r2 : s.regs 2 = .num ((M + 2 : Nat) : Int)
  r3 : s.regs 3 = .num (N : Int)
  r4 : s.regs 4 = .num (P : Int)
  r5 : s.regs 5 = .num (Q : Int)
  r10 : s.regs 10 = .num 0
  r11 : s.regs 11 = .num 1
  r13 : s.regs 13 = .num (A : Int)

/-- `Is` holds on in a state that changes only the registers of `test-prime`. -/
theorem Is.frame {M N P Q A : Nat} {s t : State} (h : Is M N P Q A s)
    (ht : t.status = .running)
    (hf : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 → t.regs r = s.regs r) :
    Is M N P Q A t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨ht, by rw [hf 0 (by decide) (by decide) (by decide) (by decide) (by decide), h2],
    by rw [hf 1 (by decide) (by decide) (by decide) (by decide) (by decide), h3],
    by rw [hf 2 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
    by rw [hf 3 (by decide) (by decide) (by decide) (by decide) (by decide), h5],
    by rw [hf 4 (by decide) (by decide) (by decide) (by decide) (by decide), h6],
    by rw [hf 5 (by decide) (by decide) (by decide) (by decide) (by decide), h7],
    by rw [hf 10 (by decide) (by decide) (by decide) (by decide) (by decide), h8],
    by rw [hf 11 (by decide) (by decide) (by decide) (by decide) (by decide), h9],
    by rw [hf 13 (by decide) (by decide) (by decide) (by decide) (by decide), h10]⟩

theorem Is.tick {M N P Q A : Nat} {s : State} (h : Is M N P Q A s) (k : Nat) :
    Is M N P Q A (Lang.tick s k) :=
  h.frame (by simpa using h.status) (fun _ _ _ _ _ _ => rfl)

/-! ## `test-prime` -/

/-- `test-prime` on `x = X`, for `X` 2 or more: `is-prime` says whether `X` is
prime, in at most `X (6 X + 7) + 4` steps. Only `d`, `left`, `count` and
`is-prime` change. -/
theorem testPrime_spec (X : Nat) (hX : 2 ≤ X) (s : State) (hs : s.status = .running)
    (hx : s.regs 6 = .num (X : Int)) (hz : s.regs 10 = .num 0) :
    ∃ t, Big testPrime s t ∧ t.status = .running ∧ Says (IsPrime X) (t.regs 12) ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 → t.regs r = s.regs r) ∧
      t.steps ≤ s.steps + X * (6 * X + 7) + 4 := by
  let s2 := exec (Op.const 7 2).instr (exec (Op.const 12 0).instr s)
  obtain ⟨t, ht, hts, -, hta, htf, htt⟩ := tryDivisors_spec (n := 6) (d := 7) (left := 8)
    (count := 9) (zero := 10) (ans := 12) ⟨by decide, by decide, by decide, by decide,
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
theorem testPair_spec (M N P Q : Nat) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hPN : P ≤ N) (hQN : Q ≤ N)
    (u : State) (hu : Is M N P Q 1 u) :
    ∃ v, Big (Stmt.block testPair) u v ∧ Is M N P Q 1 v ∧
      Says (IsPrime P ∧ IsPrime Q) (v.regs 12) ∧
      v.steps ≤ u.steps + 2 * (N * (6 * N + 7)) + 12 := by
  let u1 := exec (Op.copy 6 4).instr u
  have hu1 : u1.regs 6 = .num (P : Int) := by simp [u1, exec, State.next, setReg, hu.r4]
  obtain ⟨v1, hv1, hv1s, hv1a, hv1f, hv1t⟩ := testPrime_spec P hP u1
    (by simp [u1, exec, State.next, hu.status]) hu1
    (by simp [u1, exec, State.next, setReg, hu.r10])
  have hI1 : Is M N P Q 1 v1 := hu.frame hv1s (fun r h6 h7 h8 h9 h12 => by
    rw [hv1f r h7 h8 h9 h12]; simp [u1, exec, State.next, setReg, h6])
  have hu1t : u1.steps = u.steps + 1 := by simp [u1, exec, State.next]
  have hPc := cost_mono hPN
  have hQc := cost_mono hQN
  rcases hv1a with ⟨hp, h1⟩ | ⟨hp, h0⟩
  · -- `P` is prime: test `Q`
    let u2 := exec (Op.copy 6 5).instr (Lang.tick v1 1)
    obtain ⟨v, hv, hvs, hva, hvf, hvt⟩ := testPrime_spec Q hQ u2
      (by simp [u2, exec, State.next, hv1s]) (by simp [u2, exec, State.next, setReg, hI1.r5])
      (by simp [u2, exec, State.next, setReg, hI1.r10])
    refine ⟨v, Big.block_cons (Big.op _ _ (by simp [exec, State.next, hu.status]))
      (Big.block_cons hv1 (Big.block_cons (Big.ite_eq_true (m := 1) (n := 1) h1 hI1.r11 rfl
        (Big.seq (Big.op _ _ (by simp [exec, State.next, hv1s])) hv)) (Big.skip _))), ?_, ?_, ?_⟩
    · exact hI1.frame hvs (fun r h6 h7 h8 h9 h12 => by
        rw [hvf r h7 h8 h9 h12]; simp [u2, exec, State.next, setReg, h6])
    · rcases hva with ⟨hq, h1'⟩ | ⟨hq, h0'⟩
      · exact Or.inl ⟨⟨hp, hq⟩, h1'⟩
      · exact Or.inr ⟨fun h => hq h.2, h0'⟩
    · have : u2.steps = v1.steps + 2 := by simp [u2, exec, State.next] <;> omega
      omega
  · -- `P` is not prime
    refine ⟨_, Big.block_cons (Big.op _ _ (by simp [exec, State.next, hu.status]))
      (Big.block_cons hv1 (Big.block_cons (Big.ite_eq_false (m := 0) (n := 1) h0 hI1.r11
        (by decide) (Big.skip _)) (Big.skip _))), (hI1.tick 1).tick 1, ?_, ?_⟩
    · exact Or.inr ⟨fun h => hp h.1, by simpa using h0⟩
    · simp; omega

/-- `try-pairs` from `p = P` and `q = k + 1`, with `P + q = N`, when no pair
with a smaller `p` is a pair of primes: `answer` ends up saying whether `N` is a
sum of two primes, in at most `(k + 1)` rounds of `pairCost N` steps. -/
theorem pairs_spec (M N : Nat) :
    ∀ (k P : Nat) (s : State), P + (k + 1) = N → 2 ≤ P →
      (∀ p, 2 ≤ p → p < P → ¬ (IsPrime p ∧ IsPrime (N - p))) → Is M N P (k + 1) 1 s →
      ∃ t P' Q' A, Big tryPairs s t ∧ Is M N P' Q' A t ∧ Bit (SumOfTwoPrimes N) A ∧
        t.steps ≤ s.steps + (k + 1) * pairCost N := by
  intro k
  induction k with
  | zero =>
    intro P s hPN hP2 hno hs
    refine ⟨_, P, 1, 0, Big.fix_done (Big.ite_eq_true hs.r5 hs.r11 rfl (Big.op _ _ ?_)),
      ?_, ?_, ?_⟩
    · simp [exec, State.next, hs.status]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs
      constructor <;> simp [exec, State.next, setReg, tick, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    · right
      refine ⟨fun h => ?_, rfl⟩
      obtain ⟨p, hp2, hpN, hp, hq⟩ := (sumOfTwoPrimes_iff N).1 h
      exact hno p hp2 (by omega) ⟨hp, hq⟩
    · simp [exec, State.next, pairCost]; omega
  | succ k ih =>
    intro P s hPN hP2 hno hs
    obtain ⟨v, hv, hvI, hva, hvt⟩ := testPair_spec M N P (k + 2) hP2 (by omega) (by omega)
      (by omega) (Lang.tick s 1) (hs.tick 1)
    have hne : ((k + 1 + 1 : Nat) : Int) ≠ 1 := by omega
    rcases hva with ⟨hpq, h1⟩ | ⟨hpq, h0⟩
    · -- a pair of primes: stop
      have hbody := BigK.block_snoc hv (BigK.ite_ne_false (m := 1) (n := 1)
        (t := Stmt.block [.op (.inc 4), .op (.dec 5), .again]) h1 hvI.r11 rfl (Big.skip _))
      refine ⟨_, P, k + 2, 1, Big.fix_done (Big.ite_eq_false hs.r5 hs.r11 hne hbody),
        (hvI.tick 1).tick 1, Or.inl ⟨⟨P, k + 2, hpq.1, hpq.2, by omega⟩, rfl⟩, ?_⟩
      simp at hvt ⊢
      unfold pairCost
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.zero_le ((k + 1) * (2 * (N * (6 * N + 7)) + 20))
      omega
    · -- not both prime: try the next `p`
      let w := Lang.tick (exec (Op.dec 5).instr (exec (Op.inc 4).instr (Lang.tick v 1))) 1
      have hinc : BigK (Stmt.block [.op (.inc 4), .op (.dec 5), .again]) (Lang.tick v 1) w true :=
        BigK.seq (Big.op _ _ (by simp [exec, State.next, hvI.status, hvI.r4]))
          (BigK.seq (Big.op _ _ (by simp [exec, State.next, setReg, hvI.status, hvI.r4, hvI.r5]))
            (BigK.again _ (by simp [exec, State.next, setReg, hvI.status, hvI.r4, hvI.r5])))
      have hbody := BigK.block_snoc hv (BigK.ite_ne_true (m := 0) (n := 1) (e := Stmt.skip)
        h0 hvI.r11 (by decide) hinc)
      have hstep := BigK.ite_eq_false (t := Stmt.op (.const 13 0)) hs.r5 hs.r11 hne hbody
      simp only [past_true] at hstep
      have hwI : Is M N (P + 1) (k + 1) 1 w := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hvI
        constructor <;> simp [w, exec, State.next, setReg, tick, g1, g2, g3, g4, g5, g6, g7, g8,
          g9, g10] <;> omega
      obtain ⟨t, P', Q', A, ht, htI, htA, htt⟩ := ih (P + 1) w (by omega) (by omega)
        (fun p h2 hp hpr => by
          by_cases hpP : p = P
          · subst hpP; exact hpq ⟨hpr.1, by rw [show k + 2 = N - p by omega]; exact hpr.2⟩
          · exact hno p h2 (by omega) hpr)
        hwI
      refine ⟨t, P', Q', A, Big.fix_again hstep ht, htI, htA, ?_⟩
      have : w.steps = v.steps + 4 := by
        simp [w, exec, State.next, setReg, hvI.r4, hvI.r5] <;> omega
      simp at hvt
      unfold pairCost at htt ⊢
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      omega

/-! ## `try-evens` -/

/-- `try-evens` when `n` is past `m`: it stops at once, and every even number
up to `m` is a sum of two primes. -/
theorem evens_done (M N P Q : Nat) (h1 : M + 1 ≤ N) (h2 : N ≤ M + 2)
    (hall : ∀ n, 4 ≤ n → n < N → n % 2 = 0 → SumOfTwoPrimes n) (s : State)
    (hs : Is M N P Q 1 s) :
    ∃ (t : State) (A : Nat), Big tryEvens s t ∧ t.status = .running ∧ t.regs 13 = .num (A : Int) ∧
      Bit (UpTo M) A ∧ t.steps ≤ s.steps + 4 := by
  have hup : UpTo M := fun n h4 hn he => hall n h4 (by omega) he
  by_cases hN : N = M + 1
  · subst hN
    exact ⟨_, 1, Big.fix_done (Big.ite_ne_false hs.r3 hs.r1 rfl (Big.skip _)),
      by simpa using hs.status, by simpa using hs.r13, Or.inl ⟨hup, rfl⟩, by simp⟩
  · have hN2 : N = M + 2 := by omega
    subst hN2
    exact ⟨_, 1, Big.fix_done (Big.ite_ne_true hs.r3 hs.r1 (by omega)
      (Big.ite_ne_false hs.r3 hs.r2 rfl (Big.skip _))), by simpa using hs.status,
      by simpa using hs.r13, Or.inl ⟨hup, rfl⟩, by simp⟩

/-- `try-evens` from `n = N`, an even number from 4 to `m + 2` below which every
even number from 4 on is a sum of two primes: `answer` ends up saying whether
every even number from 4 to `m` is. With `k` such that `m + 1 ≤ N + 2 k`, it
takes at most `k` rounds of `evenCost M` steps, and 4 more. -/
theorem evens_spec (M : Nat) :
    ∀ (k N P Q : Nat) (s : State), M + 1 ≤ N + 2 * k → N ≤ M + 2 → 4 ≤ N → N % 2 = 0 →
      (∀ n, 4 ≤ n → n < N → n % 2 = 0 → SumOfTwoPrimes n) → Is M N P Q 1 s →
      ∃ (t : State) (A : Nat), Big tryEvens s t ∧ t.status = .running ∧ t.regs 13 = .num (A : Int) ∧
        Bit (UpTo M) A ∧ t.steps ≤ s.steps + k * evenCost M + 4 := by
  intro k
  induction k with
  | zero =>
    intro N P Q s h1 h2 _ _ hall hs
    obtain ⟨t, A, ht, hts, htA, hb, htt⟩ := evens_done M N P Q (by omega) h2 hall s hs
    exact ⟨t, A, ht, hts, htA, hb, by omega⟩
  | succ k ih =>
    intro N P Q s h1 h2 h4 hev hall hs
    by_cases hNM : M + 1 ≤ N
    · obtain ⟨t, A, ht, hts, htA, hb, htt⟩ := evens_done M N P Q hNM h2 hall s hs
      exact ⟨t, A, ht, hts, htA, hb, by omega⟩
    have hNM' : N ≤ M := by omega
    -- `p := 2`, `q := n - 2`
    let u := exec (Op.dec 5).instr (exec (Op.dec 5).instr (exec (Op.copy 5 3).instr
      (exec (Op.const 4 2).instr (Lang.tick (Lang.tick s 1) 1))))
    have hsI := (hs.tick 1).tick 1
    have hu : Big (Stmt.block startPairs) (Lang.tick (Lang.tick s 1) 1) u := by
      simp only [startPairs]
      exact Big.block_cons (Big.op _ _ (by simp [exec, State.next, hs.status]))
        (Big.block_cons (Big.seq (Big.op _ _ (by simp [exec, State.next, hs.status]))
          (Big.rep_succ (Big.op _ _ (by simp [exec, State.next, setReg, hs.status, hs.r3]))
            (Big.rep_succ (Big.op _ _ (by simp [exec, State.next, setReg, hs.status, hs.r3]))
              (Big.skip _)))) (Big.skip _))
    have huI : Is M N 2 (N - 3 + 1) 1 u := by
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hs
      constructor <;> simp [u, exec, State.next, setReg, tick, g1, g2, g3, g4, g5, g6, g7, g8,
        g9, g10] <;> omega
    have hut : u.steps = s.steps + 6 := by simp [u, exec, State.next, setReg, hs.r3] <;> omega
    obtain ⟨t1, P', Q', A, ht1, ht1I, ht1A, ht1t⟩ := pairs_spec M N (N - 3) 2 u (by omega)
      (by omega) (fun p h2 hp => by omega) huI
    have hpc : (N - 3 + 1) * pairCost N ≤ M * pairCost M :=
      Nat.mul_le_mul (by omega) (pairCost_mono hNM')
    have hne1 : ((N : Nat) : Int) ≠ ((M + 1 : Nat) : Int) := by omega
    have hne2 : ((N : Nat) : Int) ≠ ((M + 2 : Nat) : Int) := by omega
    rcases ht1A with ⟨hsum, rfl⟩ | ⟨hsum, rfl⟩
    · -- `n` is a sum of two primes: go on to `n + 2`
      let w := Lang.tick (exec (Op.inc 3).instr (exec (Op.inc 3).instr (Lang.tick t1 1))) 1
      have hinc : BigK (Stmt.block [Stmt.rep 2 (.op (.inc 3)), .again]) (Lang.tick t1 1) w true :=
        BigK.seq (Big.rep_succ (Big.op _ _ (by simp [exec, State.next, ht1I.status, ht1I.r3]))
          (Big.rep_succ (Big.op _ _ (by simp [exec, State.next, setReg, ht1I.status, ht1I.r3]))
            (Big.skip _))) (BigK.again _ (by simp [exec, State.next, setReg, ht1I.status, ht1I.r3]))
      have hbody := BigK.block_snoc (l := startPairs ++ [tryPairs])
        (Big.block_append (l₁ := startPairs) (l₂ := [tryPairs]) hu ht1)
        (BigK.ite_eq_true (e := Stmt.skip) ht1I.r13 ht1I.r11 rfl hinc)
      have hround := BigK.ite_ne_true (e := Stmt.skip) hs.r3 hs.r1 hne1
        (BigK.ite_ne_true (e := Stmt.skip) (by simpa using hs.r3) (by simpa using hs.r2) hne2
          hbody)
      simp only [past_true] at hround
      have hwI : Is M (N + 2) P' Q' 1 w := by
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := ht1I
        constructor <;> simp [w, exec, State.next, setReg, tick, g1, g2, g3, g4, g5, g6, g7, g8,
          g9, g10] <;> omega
      obtain ⟨t, A, ht, hts, htA, hb, htt⟩ := ih (N + 2) P' Q' w (by omega) (by omega) (by omega)
        (by omega)
        (fun n hn4 hn hne => by
          by_cases hnN : n = N
          · subst hnN; exact hsum
          · exact hall n hn4 (by omega) hne)
        hwI
      refine ⟨t, A, Big.fix_again hround ht, hts, htA, hb, ?_⟩
      have : w.steps = t1.steps + 4 := by
        simp [w, exec, State.next, setReg, ht1I.r3] <;> omega
      unfold evenCost at htt ⊢
      rw [Nat.add_mul k 1, Nat.one_mul]
      omega
    · -- `n` is not: stop with the answer 0
      have hbody := BigK.block_snoc (l := startPairs ++ [tryPairs])
        (Big.block_append (l₁ := startPairs) (l₂ := [tryPairs]) hu ht1)
        (BigK.ite_eq_false (t := Stmt.block [Stmt.rep 2 (.op (.inc 3)), .again]) ht1I.r13
          ht1I.r11 (by decide) (Big.skip _))
      have hround := Big.ite_ne_true (e := Stmt.skip) hs.r3 hs.r1 hne1
        (Big.ite_ne_true (e := Stmt.skip) (by simpa using hs.r3) (by simpa using hs.r2) hne2
          hbody)
      refine ⟨_, 0, Big.fix_done hround, by simpa using ht1I.status, by simpa using ht1I.r13,
        Or.inr ⟨fun h => hsum (h N h4 hNM' hev), rfl⟩, ?_⟩
      simp
      unfold evenCost
      rw [Nat.add_mul k 1, Nat.one_mul]
      omega

/-! ## The whole program -/

/-- Solve `Big c s ?t` for straight-line `c`. -/
local macro "big_auto" : tactic => `(tactic| (repeat' first
  | exact Big.skip _
  | (apply Big.op; simp [Op.instr, exec, State.next, setReg, init, numInit, State.init, numRegs])
  | apply Big.block_cons
  | apply Big.seq))

/-- The definitions set up the registers in 16 steps. -/
theorem defs_run (M : Nat) :
    ∃ u, Big (Stmt.block defs) (init M) u ∧ Is M 4 0 0 1 u ∧ u.steps = 16 := by
  refine ⟨?u, ?big, ?is, ?st⟩
  case big => simp only [defs, Stmt.rep]; big_auto
  case is =>
    constructor <;> simp [exec, State.next, setReg, init, numInit, State.init, numRegs] <;> omega
  case st => simp [exec, State.next, setReg, init, numInit, State.init, numRegs]

/-- The body after the definitions: `answer` says whether every even number from
4 to `m` is a sum of two primes. -/
theorem body_run (M : Nat) (s : State) (hs : Is M 4 0 0 1 s) :
    ∃ (t : State) (A : Nat), Big body s t ∧ t.status = .running ∧ t.regs 13 = .num (A : Int) ∧
      Bit (UpTo M) A ∧ t.steps ≤ s.steps + M * evenCost M + 8 := by
  have hup : M ≤ 3 → UpTo M := fun h n h4 hn _ => by omega
  by_cases h0 : M = 0
  · subst h0
    exact ⟨_, 1, Big.ite_ne_false (m := 0) (n := 0) (by simpa using hs.r0) hs.r10 rfl
      (Big.skip _), by simpa using hs.status, by simpa using hs.r13,
      Or.inl ⟨hup (by omega), rfl⟩, by simp⟩
  by_cases h1 : M = 1
  · subst h1
    exact ⟨_, 1, Big.ite_ne_true (m := 1) (n := 0) (by simpa using hs.r0) hs.r10 (by decide)
      (Big.ite_ne_false (m := 1) (n := 1) (by simpa using hs.r0) hs.r11 rfl (Big.skip _)),
      by simpa using hs.status, by simpa using hs.r13, Or.inl ⟨hup (by omega), rfl⟩,
      by simp <;> omega⟩
  obtain ⟨t, A, ht, hts, htA, hb, htt⟩ := evens_spec M M 4 0 0 (Lang.tick (Lang.tick s 1) 1)
    (by omega) (by omega) (by omega) (by decide) (fun n h4 hn _ => by omega)
    ((hs.tick 1).tick 1)
  refine ⟨_, A, Big.ite_ne_true (m := M) (n := 0) hs.r0 hs.r10 (by omega)
    (Big.ite_ne_true (m := M) (n := 1) (by simpa using hs.r0) (by simpa using hs.r11)
      (by omega) ht), by simpa using hts, by simpa using htA, hb, ?_⟩
  simp at htt ⊢
  omega

/-- The reference program answers every m in at most
`12 m⁴ + 14 m³ + 20 m² + 10 m + 26` steps. -/
theorem reference_spec (m : Nat) :
    ∃ f, (run reference.code f (init m)).status = .halted ∧
      (run reference.code f (init m)).steps ≤
        12 * m ^ 4 + 14 * m ^ 3 + 20 * m ^ 2 + 10 * m ^ 1 + 26 * m ^ 0 ∧
      Correct m (run reference.code f (init m)) := by
  obtain ⟨u, hu, huI, hut⟩ := defs_run m
  obtain ⟨t, A, ht, hts, htA, hb, htt⟩ := body_run m u huI
  have hbig : Big reference.main (init m) (exec (Op.copy 0 13).instr t) := by
    rw [reference_main]
    exact Big.seq (Big.block_append hu (Big.block_cons ht (Big.skip _)))
      (Big.op _ _ (by simp [exec, State.next, hts]))
  obtain ⟨f, hf, hfs, hfr, -, -⟩ := Program.run hbig rfl rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hfs]
    have h1 : (exec (Op.copy 0 13).instr t).steps = t.steps + 1 := by simp [exec, State.next]
    have h2 : m * evenCost m = 12 * m ^ 4 + 14 * m ^ 3 + 20 * m ^ 2 + 10 * m := by
      unfold evenCost pairCost; grind
    rw [h1]
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one]
    omega
  · have hr : (exec (Op.copy 0 13).instr t).regs 0 = t.regs 13 := by
      simp [exec, State.next, setReg]
    unfold Correct answers
    rw [hfr, hr, htA]
    rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩

end BetterBound.Problems.Goldbach
