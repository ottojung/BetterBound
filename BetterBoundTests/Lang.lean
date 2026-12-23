import BetterBound.Lang

/-!
# Examples of the language

The Scheme-like syntax translates to the machine code written out here, and the
code costs what the table in `BetterBound.Lang` says.
-/

namespace BetterBoundTests.Lang

open BetterBound BetterBound.Lang

/-- Count register 1 down from 3, adding one to register 2 each time. -/
def countdown : Stmt := [bb| (begin (const 1 3) (while (≠ 1 0) (dec 1) (inc 2))) ]

example : program countdown =
    [.const 1 3, .jeq 1 0 5, .dec 1, .inc 2, .jmp 1, .halt] := by decide

-- 1 for `const`, 3 rounds of 2 + 2, 1 to leave the loop, 1 for `halt`.
example : (run (program countdown) 100 (State.init (fun _ => .num 0) [])).steps = 15 := by
  decide +kernel

example : (run (program countdown) 100 (State.init (fun _ => .num 0) [])).regs 2 = .num 3 := by
  decide +kernel

/-- `if` with each branch, and `repeat`. -/
def branches : Stmt := [bb| (begin
  (if (= 0 1) (const 2 7) (const 2 8))
  (if (≠ 0 1) (const 3 7) (const 3 8))
  (repeat 3 (inc 4))) ]

example : program branches =
    [.jeq 0 1 3, .const 2 8, .jmp 4, .const 2 7,
     .jeq 0 1 7, .const 3 7, .jmp 8, .const 3 8,
     .inc 4, .inc 4, .inc 4, .halt] := by decide

-- Registers 0 and 1 both hold 0, so each `if` pays 1 beyond its one-step branch,
-- then 3 for `repeat` and 1 for `halt`.
example : (run (program branches) 100 (State.init (fun _ => .num 0) [])).steps = 8 := by
  decide +kernel

end BetterBoundTests.Lang
