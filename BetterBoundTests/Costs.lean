import BetterBound.Rules
import BetterBound.Reader
/-! # What single expressions cost, checked by Lean -/
namespace BetterBound.Examples

/-- The steps of the last procedure of `p`, called with `args`. -/
def cost (p : Program) (args : List Val) : Option Nat := do
  let g ← p.getLast?
  (eval p 20 args g.body ⟨[], 0⟩).map (·.2.steps)

-- a call is free, and so is the constant 5; reading x and y costs 2, and foo gives back a constant
example : cost (scheme! "(define (foo x y z) 7) (define (main x y) (foo x y 5))") [.int 3, .int 4]
  = some 2 := by decide +kernel
example : cost (scheme! "(define (main x) (= 1 0))") [.int 1] = some 1 := by decide +kernel
example : cost (scheme! "(define (main x) (= 1 x))") [.int 1] = some 2 := by decide +kernel
example : cost (scheme! "(define (main x) (= 1 (+ 0 0)))") [.int 1] = some 3 := by decide +kernel
example : cost (scheme! "(define (main x) (= 1 (+ 0 x)))") [.int 1] = some 4 := by decide +kernel
-- the same work costs the same, nested or named first
example : cost (scheme! "(define (main a b) (= 1 (+ a b)))") [.int 1, .int 0] = some 5 := by
  decide +kernel
example : cost (scheme! "(define (main a b) (let* ((s (+ a b))) (= 1 s)))") [.int 1, .int 0]
  = some 5 := by decide +kernel
example : cost (scheme! "(define (main x) (if x 5 6))") [.bool true] = some 2 := by decide +kernel
example : cost (scheme! "(define (main i n) (if (= i n) #t #f))") [.int 1, .int 1] = some 5 := by
  decide +kernel
-- the length of the numbers
example : cost (scheme! "(define (main i) (+ i 1))") [.int 0] = some 2 := by decide +kernel
example : cost (scheme! "(define (main i) (+ i 1))") [.int 1] = some 3 := by decide +kernel
example : cost (scheme! "(define (main i) (+ i 1))") [.int 1000] = some 11 := by decide +kernel
example : cost (scheme! "(define (main x y) (+ x y))") [.int 200, .int (-199)] = some 10 := by
  decide +kernel
example : cost (scheme! "(define (main x) (= x 3))") [.int 1000000] = some 3 := by decide +kernel
example : cost (scheme! "(define (main i n) (if (= i n) #t #f))") [.int 1000, .int 1000]
  = some 14 := by decide +kernel
example : cost (scheme! "(define (main x) (let* ((s (+ 0 x))) (= 1 s)))") [.int 1] = some 4 := by
  decide +kernel
-- vectors
example : cost (scheme! "(define (main x) (vector-ref (make-vector 256 0) x))") [.int 3]
  = some (257 + 3) := by decide +kernel
example : cost (scheme! "(define (main x) (make-vector 256 0))") [.int 3] = some 257 := by
  decide +kernel
example : cost (scheme! "(define (main x) (vector 1 2 3))") [.int 1] = some 4 := by decide +kernel
end BetterBound.Examples
