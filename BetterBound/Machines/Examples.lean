import BetterBound.Machines
import BetterBound.Reader
/-! # The comparison with known machines: sample runs, and what the proofs rest on

Nothing imports this file. `lake build BetterBound.Machines.Examples` checks it. -/
namespace BetterBound.Examples
open BetterBound.Machines

/-- Run a machine for at most `fuel` steps, and give the cost and the last configuration. -/
def runFor {α : Type} (next : α → Option (α × Nat)) : Nat → α → Nat → Option (Nat × α)
  | 0, _, _ => none
  | fuel + 1, c, t => match next c with
    | none => some (t, c)
    | some (c', k) => runFor next fuel c' (t + k)

-- the word RAM: 3 - 5 is 254 with words of 8 digits, and 200 * 2 keeps the lowest digits
example : (runFor (WordRam.step 8 [.const 1 3, .const 2 5, .compute .sub 3 1 2, .const 4 200,
    .const 5 2, .compute .mul 6 4 5]) 20 (WordRam.start []) 0).map
    (fun (t, c) => (t, c.reg 3, c.reg 6)) = some (6, 254, 144) := by decide +kernel

-- the RAM that pays for each digit: 1 for the constant, then 3 + 10 for adding 5 and 1000
example : (runFor (LogRam.step [.const 1 1000, .add 2 0 1]) 20 (LogRam.start [5]) 0).map
    (fun (t, c) => (t, c.mem 2)) = some (14, 1005) := by decide +kernel

/-- Adds up a vector, and gives the sum, its digits, and 3 less the sum. -/
def sample : Program := scheme! "
(define (go v i sum)
  (if (= i (vector-length v))
      (vector sum (number->vector sum) (- 3 sum))
      (go v (+ i 1) (+ sum (vector-ref v i)))))
(define (main v) (go v 0 0))"

example : sample.valid = true := by decide +kernel

/-- `sample` as a program of the word RAM. The registers up to 29 are enough for it. -/
def sampleRam : List WordRam.Instr :=
  let body : List WordRam.Instr :=
    (wordTarget 30 0 0 (by decide) (by decide)).flat 60 (lowMain sample)
  WordRam.loads 30 ++ (body ++ [.const 6 5, .store 6 5])

/-- The first cells of the vector that cell 5 names at the end, on the input `(vector 5 -2 10)`, with
numbers between -100 and 100 and words of 20 digits. -/
def sampleRun : Option (List Nat) :=
  let x := input 30 101 [.vec [.int 5, .int (-2), .int 10]]
  (runFor (WordRam.step 20 sampleRam) 2000 (WordRam.start x) 0).map fun (_, c) =>
    let a := c.mem 5
    [c.mem a, c.mem (a + 1), c.mem (a + 3)]

/-- info: some [3, 114, 91] -/ -- three cells, 13 + 101, and -10 + 101
#guard_msgs in #eval sampleRun

/-! Only the three usual axioms of Lean. -/

/-- info: 'BetterBound.Machines.Turing.copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Turing.copies
/-- info: 'BetterBound.Machines.LogRam.copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LogRam.copies
/-- info: 'BetterBound.Machines.LogRam.copies_us' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LogRam.copies_us
/-- info: 'BetterBound.Machines.WordRam.copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WordRam.copies
/-- info: 'BetterBound.Machines.WordRam.copies_us' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WordRam.copies_us
/-- info: 'BetterBound.Machines.sums_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sums_gap
/-- info: 'BetterBound.Machines.LogRam.all_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LogRam.all_slow

end BetterBound.Examples
