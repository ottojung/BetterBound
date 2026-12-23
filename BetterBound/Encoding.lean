import BetterBound.Machine

/-!
# Canonical program encoding

The size cap P of a problem is measured on this canonical byte encoding of the
whole program. Each instruction is one opcode byte followed by its operands,
each written as an unsigned LEB128 number (7 bits per byte). Literals therefore
cost bytes in proportion to their number of binary digits, so large embedded
data cannot hide in a literal.
-/

namespace BetterBound

/-- The number of bytes of `n` in unsigned LEB128, computed with fuel so that the
kernel can evaluate it. -/
def lebLenAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 128 then 1 else 1 + lebLenAux fuel (n / 128)

/-- The number of bytes of `n` in unsigned LEB128. -/
def lebLen (n : Nat) : Nat := lebLenAux n n

/-- The operands of an instruction, in encoding order. -/
def Instr.operands : Instr → List Nat
  | .const d n => [d, n]
  | .inc r => [r]
  | .dec r => [r]
  | .copy d s => [d, s]
  | .jmp t => [t]
  | .jeq a b t => [a, b, t]
  | .mkvec d l => [d, l]
  | .read d v i => [d, v, i]
  | .write v i b => [v, i, b]
  | .len d v => [d, v]
  | .toNum d v => [d, v]
  | .toBits d s => [d, s]
  | .halt => []

/-- Bytes of one encoded instruction: the opcode byte and its operands. -/
def Instr.byteSize (i : Instr) : Nat :=
  1 + (i.operands.map lebLen).sum

/-- Bytes of the whole encoded program. -/
def Program.byteSize (p : Program) : Nat :=
  (p.map Instr.byteSize).sum

end BetterBound
