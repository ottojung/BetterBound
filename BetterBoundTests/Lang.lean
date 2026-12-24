import BetterBound.SchemeSyntax

/-!
# Examples of the language

Scheme programs translate to the machine code written out here, and the code
costs what `BetterBound.Scheme` and the table in `BetterBound.Lang` say.
-/

namespace BetterBoundTests.Lang

open BetterBound BetterBound.Lang BetterBound.Scheme

/-- Count down from 3, adding one to `total` each round. -/
def countdown : Scheme.Program := scheme! "
(define (countdown x)
  (define counter 3)
  (define total 0)
  (define zero 0)
  (define (loop)
    (if (not (= counter zero))
        (begin
          (set! counter (- counter 1))
          (set! total (+ total 1))
          (loop))))
  (loop)
  total)"

-- Variables are registers in the order the program names them.
example : countdown.result = 2 := rfl

-- The call of itself becomes a jump back to the test. The `jmp 8` after it is the
-- jump past the empty other branch of the `if`, which is never run. The answer is
-- copied into register 0 at the end.
example : countdown.code =
    [.const 1 3, .const 2 0, .const 3 0, .jeq 1 3 8, .dec 1, .inc 2, .jmp 3, .jmp 8, .copy 0 2,
     .halt] := by
  decide +kernel

-- 3 definitions, 3 rounds of 2 + 2, 1 to leave the loop, 1 for the copy and 1
-- for `halt`.
example : (run countdown.code 100 (State.init (fun _ => .num 0) [])).steps = 18 := by
  decide +kernel

example : (run countdown.code 100 (State.init (fun _ => .num 0) [])).regs 0 = .num 3 := by
  decide +kernel

/-- The same count as a loop with a parameter: each call stores its argument. -/
def countParam : Scheme.Program := scheme! "
(define (count x)
  (define total 0)
  (define zero 0)
  (define (loop n)
    (if (not (= n zero))
        (begin (set! total (+ total 1)) (loop (- n 1)))))
  (loop 3)
  total)"

-- 2 definitions, 1 to store the first argument, 3 rounds of 2 + 2, where `(- n 1)`
-- stores the next argument, 1 to leave, 1 for the copy and 1 for `halt`.
example : (run countParam.code 100 (State.init (fun _ => .num 0) [])).steps = 18 := by
  decide +kernel

/-- Numbers go below 0. -/
def below : Scheme.Program := scheme! "
(define (below x)
  (define y 0)
  (set! y (- y 2))
  y)"

example : (run below.code 100 (State.init (fun _ => .num 0) [])).regs 0 = .num (-2) := by
  decide +kernel

/-- A procedure without a loop is put in place, so calling it costs only its
own forms. -/
def helper : Scheme.Program := scheme! "
(define (helper x)
  (define a 0)
  (define (bump) (set! a (+ a 1)))
  (bump)
  (bump)
  a)"

example : helper.code = [.const 1 0, .inc 1, .inc 1, .copy 0 1, .halt] := by decide +kernel

/-- A loop that leaves as soon as it finds a 1: the call of itself is the last step
of one branch of an inner `if`, so it becomes `again`, a jump back to the top. -/
def firstOne : Scheme.Program := scheme! "
(define (first-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define bit 0)
  (define one 1)
  (define (look)
    (if (not (= pos n))
        (begin
          (set! bit (vector-ref bits pos))
          (if (= bit one) (set! n pos) (begin (set! pos (+ pos 1)) (look))))))
  (look)
  pos)"

example : firstOne.code =
    [.len 1 0, .const 2 0, .const 3 0, .const 4 1,
     .jeq 2 1 12, .read 3 0 2, .jeq 3 4 10, .inc 2, .jmp 4, .jmp 11, .copy 1 2, .jmp 12,
     .copy 0 2, .halt] := by decide +kernel

-- On 0 0 1: 4 definitions, two rounds of 5 (test, read, test, add, jump back),
-- then 5 to find the 1 (test, read, test, copy, jump past the end of the loop),
-- 1 for the copy and 1 for `halt`: 21. The `jmp 11` after the jump back is
-- never run, so it costs nothing.
example : (run firstOne.code 100 (State.init (fun r => if r = 0 then .vec 0 else .num 0)
    [[false, false, true]])).steps = 21 := by decide +kernel

example : (run firstOne.code 100 (State.init (fun r => if r = 0 then .vec 0 else .num 0)
    [[false, false, true]])).regs 0 = .num 2 := by decide +kernel

/-- Calling itself anywhere but as the last step is refused, because it would need
a stack: here `(f)` comes before `(set! a ...)`. -/
def notTail : Scheme.Program :=
  ⟨"g", ["x", "a", "f"], [(1, .lit 0)],
    [⟨"f", [], .ifThen (.ne 1 0) (.seq (.call 0 []) (.set 1 (.add 1 1)))⟩], [.call 0 []], 1⟩

example : notTail.valid = false := by decide +kernel

-- The rules hold for these programs.
example : [countdown, countParam, below, helper, firstOne].all (·.valid) = true := by
  decide +kernel

end BetterBoundTests.Lang
