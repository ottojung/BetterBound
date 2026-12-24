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

-- The loop becomes a jump back to its test; the answer is copied into
-- register 0 at the end.
example : countdown.code =
    [.const 1 3, .const 2 0, .const 3 0, .jeq 1 3 7, .dec 1, .inc 2, .jmp 3, .copy 0 2, .halt] := by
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

-- The rules hold for these programs.
example : [countdown, countParam, below, helper].all (·.valid) = true := by decide +kernel

end BetterBoundTests.Lang
