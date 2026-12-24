import BetterBound.Machine
import BetterBound.Encoding

/-!
# Machine examples

Small runs whose costs follow directly from the machine intent records.
-/

namespace BetterBoundTests.Machine

open BetterBound

def start : State := State.init zeroRegs []

/-- Making a vector of 5 cells costs 1 + 2·5 = 11 steps; the two other
instructions cost one step each. -/
example : (run [.const 1 5, .mkvec 2 1, .halt] 3 start).steps = 13 := by decide +kernel
example : (run [.const 1 5, .mkvec 2 1, .halt] 3 start).heap = [List.replicate 5 false] := by
  decide +kernel

/-- Converting the 3-cell vector 1,0,1 (least significant first) gives 5 and
costs 1 + 2·3 = 7 steps. -/
def bits101 : State := State.init (fun r => if r = 0 then .vec 0 else .num 0) [[true, false, true]]
example : (run [.toNum 1 0, .halt] 2 bits101).regs 1 = .num 5 := by decide +kernel
example : (run [.toNum 1 0, .halt] 2 bits101).steps = 8 := by decide +kernel

/-- Converting 6 gives the vector 0,1,1 and costs 1 + 2·3 = 7 steps. -/
example : (run [.const 1 6, .toBits 2 1, .halt] 3 start).heap = [[false, true, true]] := by
  decide +kernel
example : (run [.const 1 6, .toBits 2 1, .halt] 3 start).steps = 9 := by decide +kernel

/-- Copying a register that holds a vector shares the vector: a write through the
copy is seen through the original. -/
def shareProg : Program :=
  [.const 1 2, .mkvec 2 1, .copy 3 2, .const 4 1, .write 3 0 4, .read 5 2 0, .halt]
example : (run shareProg 7 start).regs 5 = .num 1 := by decide +kernel

/-- Reading past the end of a vector is a fault. -/
example : (run [.const 1 1, .mkvec 2 1, .read 3 2 1, .halt] 4 start).status = .faulted := by
  decide +kernel

/-- Numbers are whole numbers: subtracting one from 0 gives -1. -/
example : (run [.const 1 0, .dec 1, .halt] 3 start).regs 1 = .num (-1) := by decide +kernel

/-- Storing a number other than 0 or 1 in a cell is a fault. -/
example : (run [.const 1 2, .mkvec 2 1, .const 3 0, .const 4 5, .write 2 3 4, .halt] 6
    start).status = .faulted := by decide +kernel

/-- Converting a negative number into a vector is a fault. -/
example : (run [.const 1 0, .dec 1, .toBits 2 1, .halt] 4 start).status = .faulted := by
  decide +kernel

/-- Making a vector of negative length is a fault. -/
example : (run [.const 1 0, .dec 1, .mkvec 2 1, .halt] 4 start).status = .faulted := by
  decide +kernel

/-- Reading at a negative position is a fault. -/
example : (run [.const 1 1, .mkvec 2 1, .const 3 0, .dec 3, .read 4 2 3, .halt] 6
    start).status = .faulted := by decide +kernel

/-- Running off the end of the program is a fault, not a halt. -/
example : (run [.const 1 1] 2 start).status = .faulted := by decide +kernel

/-- Size cap examples: one byte per opcode and per small operand. -/
example : Program.byteSize [.const 1 5, .halt] = 4 := by decide +kernel
example : Program.byteSize [.const 0 300] = 4 := by decide +kernel

end BetterBoundTests.Machine
