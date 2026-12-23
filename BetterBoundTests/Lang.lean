import BetterBound.Scheme

/-!
# Examples of the language

The Scheme syntax translates to the machine code written out here, and the code
costs what the table in `BetterBound.Lang` says.
-/

namespace BetterBoundTests.Lang

open BetterBound BetterBound.Lang

scheme_variables x counter total zero

/-- Count `counter` down from 3, adding one to `total` each time. -/
def countdown : Scheme := [scheme|
  (define (countdown x)
    (set! counter 3)
    (while (not (= counter zero))
      (set! counter (- counter 1))
      (set! total (+ total 1)))
    total) ]

-- The names stand for registers in the order they were declared.
example : countdown.input = 0 ∧ countdown.output = 2 := ⟨rfl, rfl⟩

-- The program copies `total` into register 0 at the end, where the answer is
-- read; it needs no copy at the start, because `x` is register 0.
example : countdown.code =
    [.const 1 3, .jeq 1 3 5, .dec 1, .inc 2, .jmp 1, .copy 0 2, .halt] := by decide

-- 1 for setting `counter`, 3 rounds of 2 + 2, 1 to leave the loop, 1 for the
-- copy and 1 for `halt`.
example : (run countdown.code 100 (State.init (fun _ => .num 0) [])).steps = 16 := by
  decide +kernel

example : (run countdown.code 100 (State.init (fun _ => .num 0) [])).regs 0 = .num 3 := by
  decide +kernel

/-- `if` with each kind of condition, and adding a constant. -/
def branches : Stmt := [scheme| (begin
  (if (= x counter) (set! total 7) (set! total 8))
  (if (not (= x counter)) (set! zero 7) (set! zero 8))
  (set! counter (+ counter 3))) ]

example : program branches =
    [.jeq 0 1 3, .const 2 8, .jmp 4, .const 2 7,
     .jeq 0 1 7, .const 3 7, .jmp 8, .const 3 8,
     .inc 1, .inc 1, .inc 1, .halt] := by decide

-- Both registers hold 0, so each `if` pays 1 beyond its one-step branch, then 3
-- for adding 3 and 1 for `halt`.
example : (run (program branches) 100 (State.init (fun _ => .num 0) [])).steps = 8 := by
  decide +kernel

/-- A piece used inside another, and storing a sum in a new variable. -/
def addTwo : Stmt := [scheme| (set! total (+ counter 2)) ]

def usesPiece : Stmt := [scheme| (begin (set! counter 5) (addTwo)) ]

example : program usesPiece = [.const 1 5, .copy 2 1, .inc 2, .inc 2, .halt] := by decide

-- A program whose input variable is not register 0 starts by copying register 0
-- into it.
def moved : Scheme := ⟨1, .skip, 1⟩

example : moved.code = [.copy 1 0, .copy 0 1, .halt] := by decide

end BetterBoundTests.Lang
