import BetterBound.SchemeSyntax
import BetterBound.Problems.ContainsOne.Reference
import BetterBound.Problems.SortBytes.Reference
import BetterBound.Problems.Palindrome.Reference
import BetterBound.Problems.BalancedBrackets.Reference
import BetterBound.Problems.BestTrade.Reference
import BetterBound.Problems.FibonacciLastDigit.Reference
import BetterBound.Problems.Josephus.Reference
import BetterBound.Problems.TakeAway.Reference
import BetterBound.Problems.SquareRoot.Reference
import BetterBound.Problems.FewestCoins.Reference
import BetterBound.Problems.Rule30.Reference
import BetterBound.Problems.AbundantNumber.Reference
import BetterBound.Problems.SumOfThreeSquares.Reference
import BetterBound.Problems.TwinPrimes.Reference
import BetterBound.Problems.ThreeInARow.Reference
import BetterBound.Problems.RepairBit.Reference
import BetterBound.Problems.ThreeFriends.Reference
import BetterBound.Problems.GreatestCommonDivisor.Reference
import BetterBound.Problems.LargestNumber.Reference
import BetterBound.Problems.LookUp.Reference
import BetterBound.Problems.RepeatedNumber.Reference
import BetterBound.Problems.CountInversions.Reference

/-!
# Programs to run in an ordinary R5RS Scheme

Each case is a program and the inputs to run it on. `bb-r5rs` runs every case
on the machine and writes, for each input, the program as R5RS text with the
prelude in front and the machine's answer. `scripts/test-r5rs.sh` then runs the
text in an R5RS interpreter and checks that it gives the same answer, or that
both stop with an error.
-/

namespace BetterBoundTests.R5RS

open BetterBound BetterBound.Scheme

/-- An input: a whole number or a bit vector, put in register 0. -/
inductive Input where
  | num (n : Int)
  | bits (bs : List Bool)

/-- Bits from 0s and 1s. -/
def b (xs : List Nat) : Input := .bits (xs.map (· == 1))

/-- The bits of a list of numbers, `k` for each, least significant bit first. -/
def nums (k : Nat) (xs : List Nat) : Input :=
  .bits (xs.flatMap fun x => (List.range k).map fun i => x / 2 ^ i % 2 == 1)

/-- The bits of a list of bytes. -/
def bytes (xs : List Nat) : Input := nums 8 xs

/-- Whether R5RS and the machine are expected to differ: only where the machine
stops because a program stores something other than 0 or 1 in a vector, which
R5RS allows. Such a program is never correct, so it is never accepted. -/
structure Case where
  name : String
  program : Scheme.Program
  inputs : List Input
  /-- Inputs where the machine stops with an error but R5RS gives this answer. -/
  differs : List (Nat × String) := []

def negative : Scheme.Program := scheme! "
(define (shift x)
  (define y 0)
  (set! y (- x 5))
  y)"

def twice : Scheme.Program := scheme! "
(define (twice x)
  (define acc 0)
  (define (count k)
    (if (not (= k x))
        (begin (set! acc (+ acc 2)) (count (+ k 1)))))
  (count 0)
  acc)"

def toVec : Scheme.Program := scheme! "
(define (to-vector x)
  (define v (number->vector x))
  v)"

def toNum : Scheme.Program := scheme! "
(define (to-number v)
  (define n (vector->number v))
  n)"

def countDown : Scheme.Program := scheme! "
(define (count-down x)
  (define steps 0)
  (define zero 0)
  (define (loop n)
    (if (= n zero)
        (set! steps (+ steps 100))
        (begin (set! steps (+ steps 1)) (loop (- n 1)))))
  (loop x)
  steps)"

def swapArgs : Scheme.Program := scheme! "
(define (swap-args x)
  (define out 0)
  (define limit 3)
  (define (go a b)
    (if (not (= a limit))
        (begin (set! out b) (go (+ a 1) (+ b 10)))))
  (go 0 x)
  out)"

/-- `(+ x 0)` is no expression of the language: on a vector the machine does nothing where
R5RS stops. -/
example : swapArgs.valid = true ∧
    { swapArgs with body := .set 1 (.add 0 0) :: swapArgs.body }.valid = false ∧
    { swapArgs with body := .set 1 (.add 0 1) :: swapArgs.body }.valid = true := by decide +kernel

def storeFive : Scheme.Program := scheme! "
(define (store-five x)
  (define v (make-vector x 0))
  (define i 0)
  (define five 5)
  (vector-set! v i five)
  v)"

def readPast : Scheme.Program := scheme! "
(define (read-past v)
  (define n (vector-length v))
  (define bit 0)
  (set! bit (vector-ref v n))
  bit)"

def makeVec : Scheme.Program := scheme! "
(define (make x)
  (define v (make-vector x 0))
  v)"

def compareVec : Scheme.Program := scheme! "
(define (compare v)
  (define n 0)
  (if (= v n) (set! n 1) (set! n 2))
  n)"

def writeBits : Scheme.Program := scheme! "
(define (write-bits x)
  (define v (make-vector x 0))
  (define i 0)
  (define one 1)
  (define (fill)
    (if (not (= i x))
        (begin (vector-set! v i one) (set! i (+ i 2)) (fill))))
  (fill)
  v)"

/-- Leaves its loop early: stops at the first 1, and answers -1 if there is none. -/
def firstOne : Scheme.Program := scheme! "
(define (first-one bits)
  (define n (vector-length bits))
  (define answer 0)
  (define bit 0)
  (define one 1)
  (define (look i)
    (if (= i n)
        (set! answer (- answer 1))
        (begin
          (set! bit (vector-ref bits i))
          (if (= bit one)
              (set! answer i)
              (look (+ i 1))))))
  (look 0)
  answer)"

/-- Calls itself from both branches of an inner `if`. -/
def zigzag : Scheme.Program := scheme! "
(define (zigzag x)
  (define steps 0)
  (define zero 0)
  (define flag 0)
  (define (walk n)
    (if (= n zero)
        (set! steps (+ steps 100))
        (if (= flag zero)
            (begin (set! flag 1) (set! steps (+ steps 1)) (walk (- n 1)))
            (begin (set! flag 0) (set! steps (+ steps 2)) (walk (- n 1))))))
  (walk x)
  steps)"

/-- A loop that leaves early, inside another one that does, each called with an
argument. -/
def nestedLoops : Scheme.Program := scheme! "
(define (nested x)
  (define total 0)
  (define zero 0)
  (define three 3)
  (define (inner k)
    (if (not (= k zero))
        (if (= k three)
            (set! total (+ total 10))
            (begin (set! total (+ total 1)) (inner (- k 1))))))
  (define (outer m)
    (if (not (= m zero))
        (begin
          (inner m)
          (if (= total zero)
              (set! total 1)
              (outer (- m 1))))))
  (outer x)
  (inner 2)
  total)"

def cases : List Case := [
  { name := "contains-one", program := Problems.ContainsOne.reference,
    inputs := [b [], b [0], b [1], b [0, 0, 0], b [0, 1, 0], b [0, 0, 1], b [1, 1, 1, 0]] },
  { name := "sort-bytes", program := Problems.SortBytes.reference,
    inputs := [bytes [], bytes [7], bytes [200, 3, 77], bytes [5, 5, 1], bytes [255, 0, 128, 64],
      bytes [1, 2, 3], bytes [9, 8, 7, 6, 5]] },
  { name := "palindrome", program := Problems.Palindrome.reference,
    inputs := [b [], b [1], b [0, 1], b [1, 0, 1], b [0, 1, 1, 0], b [1, 1, 0, 1]] },
  { name := "balanced-brackets", program := Problems.BalancedBrackets.reference,
    inputs := [b [], b [1], b [0], b [1, 0], b [0, 1], b [1, 1, 0, 0], b [1, 0, 0, 1], b [1, 1, 0,
      1, 0, 0]] },
  { name := "best-trade", program := Problems.BestTrade.reference,
    inputs := [b [], b [0], b [1], b [1, 0, 1, 1, 0], b [0, 0, 0], b [1, 1, 0, 1, 0, 0, 1]] },
  { name := "fibonacci-last-digit", program := Problems.FibonacciLastDigit.reference,
    inputs := [.num 0, .num 1, .num 2, .num 7, .num 10, .num 23] },
  { name := "josephus", program := Problems.Josephus.reference,
    inputs := [.num 1, .num 2, .num 5, .num 8, .num 13] },
  { name := "take-away", program := Problems.TakeAway.reference,
    inputs := [.num 0, .num 1, .num 2, .num 4, .num 7, .num 9, .num 14] },
  { name := "square-root", program := Problems.SquareRoot.reference,
    inputs := [.num 0, .num 1, .num 3, .num 4, .num 20, .num 49, .num 99] },
  { name := "fewest-coins", program := Problems.FewestCoins.reference,
    inputs := [.num 0, .num 4, .num 30, .num 67, .num 99] },
  { name := "rule-30", program := Problems.Rule30.reference,
    inputs := [.num 0, .num 1, .num 2, .num 3, .num 6, .num 11] },
  { name := "abundant-number", program := Problems.AbundantNumber.reference,
    inputs := [.num 0, .num 1, .num 6, .num 10, .num 12, .num 18, .num 20] },
  { name := "sum-of-three-squares", program := Problems.SumOfThreeSquares.reference,
    inputs := [.num 0, .num 3, .num 5, .num 7, .num 14, .num 15] },
  { name := "twin-primes", program := Problems.TwinPrimes.reference,
    inputs := [.num 0, .num 1, .num 2, .num 3, .num 4] },
  { name := "three-in-a-row", program := Problems.ThreeInARow.reference,
    inputs := [b [1, 0, 0, 0, 1, 0, 0, 0, 1], b [0, 0, 0, 0, 0, 0, 0, 0, 0], b [1, 1, 0, 0, 0, 1,
      0, 0, 0], b [0, 0, 1, 0, 1, 0, 1, 0, 0], b [0, 1, 0, 0, 1, 0, 0, 1, 0]] },
  { name := "repair-bit", program := Problems.RepairBit.reference,
    inputs := [b [1, 1, 1, 0, 0, 1, 0], b [1, 1, 1, 0, 0, 0, 0], b [0, 0, 0, 0, 0, 0, 0], b [0, 0,
      0, 1, 0, 0, 0], b [1, 1, 1, 1, 1, 1, 0]] },
  { name := "three-friends", program := Problems.ThreeFriends.reference,
    inputs := [b [0], b [1, 0, 0], b [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0], b [1, 1, 1, 0, 0, 1,
      0, 1, 0, 1, 0, 1, 0]] },
  { name := "greatest-common-divisor", program := Problems.GreatestCommonDivisor.reference,
    inputs := [nums 16 [0, 0], nums 16 [12, 18], nums 16 [0, 5], nums 16 [9, 0], nums 16 [35, 64],
      nums 16 [21, 14]] },
  { name := "largest-number", program := Problems.LargestNumber.reference,
    inputs := [bytes [], bytes [0], bytes [200, 3, 77], bytes [5, 5], bytes [1, 255, 254]] },
  { name := "look-up", program := Problems.LookUp.reference,
    inputs := [nums 10 [5], nums 10 [5, 2, 5, 9], nums 10 [6, 2, 5, 9], nums 10 [0, 0], nums 10
      [1023, 1, 1023]] },
  { name := "repeated-number", program := Problems.RepeatedNumber.reference,
    inputs := [nums 16 [], nums 16 [7], nums 16 [7, 5, 9, 5], nums 16 [7, 5, 9], nums 16 [65535,
      65535]] },
  { name := "count-inversions", program := Problems.CountInversions.reference,
    inputs := [bytes [], bytes [7], bytes [5, 2, 4, 1], bytes [1, 2, 3], bytes [255, 0]] },
  { name := "negative", program := negative, inputs := [.num 3, .num 0, .num (-2), .num 100] },
  { name := "twice", program := twice, inputs := [.num 0, .num 1, .num 5] },
  { name := "count-down", program := countDown, inputs := [.num 0, .num 3, .num 10] },
  { name := "swap-args", program := swapArgs, inputs := [.num 7, .num (-4)] },
  { name := "to-vector", program := toVec,
    inputs := [.num 0, .num 1, .num 6, .num 255, .num (-3), b [1]] },
  { name := "to-number", program := toNum, inputs := [b [], b [1, 0, 1], b [0, 0, 0, 1], .num 5] },
  { name := "write-bits", program := writeBits, inputs := [.num 0, .num 2, .num 6, .num 3] },
  { name := "store-five", program := storeFive, inputs := [.num 2, .num 0],
    differs := [(0, "#(5 0)")] },
  { name := "read-past", program := readPast, inputs := [b [], b [1, 1]] },
  { name := "make-vector", program := makeVec, inputs := [.num 3, .num 0, .num (-1)] },
  { name := "compare-vector", program := compareVec, inputs := [b [1], .num 0, .num 4] },
  { name := "first-one", program := firstOne,
    inputs := [b [], b [0], b [1], b [0, 0, 1, 1], b [0, 0, 0], .num 3] },
  { name := "zigzag", program := zigzag, inputs := [.num 0, .num 1, .num 4, .num 7] },
  { name := "nested", program := nestedLoops, inputs := [.num 0, .num 1, .num 2, .num 5] }
]

-- Every case is a valid program.
example : cases.all (·.program.valid) = true := by decide +kernel

end BetterBoundTests.R5RS
