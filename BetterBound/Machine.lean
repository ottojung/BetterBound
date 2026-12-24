/-!
# The Better Bound machine

This file defines the one authoritative execution semantics of Better Bound
(intent `$id-3486962175440387`). It uses only Lean's core library, so tools
built from it need no Mathlib.

* Registers are numbered by natural numbers. Each holds a whole number, which
  may be negative (`$id-6620417203856112`), or a reference to a bit vector
  (`$id-9190100957724402`). Every register starts as the number 0 unless the
  problem's input encoding sets it.
* There is no raw memory. Programs store data in bit vectors that they make
  (`$id-2713595934333331`).
* Every instruction costs one step, except making a vector of `n` cells and the
  two conversions, which cost `1 + 2n` steps (`$id-5812189633479178`,
  `$id-2444465126900137`).
* Copying a register that holds a vector shares that vector
  (`$id-1238914371782946`).

Choices made by this implementation, not yet by the design (see
`docs/implementation-notes.md`):

* Cell 0 of a converted vector holds the least significant binary digit.
* Any instruction applied to a value of the wrong kind, an out-of-range cell, or
  a jump past the end of the program stops the machine with a fault. So do
  making a vector of negative length, writing a number other than 0 or 1 into a
  cell, and converting a negative number into a vector
  (`$id-6620417203856112`). A faulted run never counts as correct.
-/

namespace BetterBound

/-- The value held by a register: a whole number, or a reference to one of the
vectors the run has made, by its position in the heap. -/
inductive Val where
  | num (n : Int)
  | vec (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Registers are named by natural numbers. -/
abbrev Reg := Nat

/-- The instruction set. -/
inductive Instr where
  /-- `dst := n`, where `n` is a literal written in the program. -/
  | const (dst : Reg) (n : Nat)
  /-- Add one to a number. -/
  | inc (r : Reg)
  /-- Subtract one from a number. -/
  | dec (r : Reg)
  /-- `dst := src`. A vector is shared, not copied. -/
  | copy (dst src : Reg)
  /-- Jump to instruction `target`. -/
  | jmp (target : Nat)
  /-- Jump to `target` if the numbers in `a` and `b` are equal. -/
  | jeq (a b : Reg) (target : Nat)
  /-- Make a new vector of `n` cells, all 0, where `n` is the number in `len`.
  Costs `1 + 2n` steps. A negative `n` is a fault. -/
  | mkvec (dst len : Reg)
  /-- `dst := ` the bit in cell `i` of vector `v`, as the number 0 or 1. -/
  | read (dst v i : Reg)
  /-- Set cell `i` of vector `v` to the number in `b`, which must be 0 or 1. -/
  | write (v i b : Reg)
  /-- `dst := ` the number of cells of vector `v`. -/
  | len (dst v : Reg)
  /-- `dst := ` the number spelled by the whole vector `v` in binary, cell 0 being
  the least significant digit. Costs `1 + 2n` steps for a vector of `n` cells. -/
  | toNum (dst v : Reg)
  /-- `dst := ` a new vector holding the binary digits of the number in `src`,
  least significant first, with no leading zeros. Costs `1 + 2n` steps for `n`
  digits. A negative number is a fault. -/
  | toBits (dst src : Reg)
  /-- Stop the run. -/
  | halt
  deriving DecidableEq, Repr

/-- A program is a list of instructions; execution starts at instruction 0. -/
abbrev Program := List Instr

/-- Whether a run is still going. -/
inductive Status where
  | running
  | halted
  | faulted
  deriving DecidableEq, Repr

/-- The whole state of the machine. `steps` counts the cost paid so far.

`made` and `widest` record how much memory the run has used beyond its input,
for problems that limit memory (`BetterBound.Space`). Like `steps`, they change
nothing about what the program does:

* `made` counts the cells of every vector the run has made, plus one for each
  such vector. Vectors are never freed, so a vector the program no longer uses
  still counts. The input's own vectors are not counted, and writing to them
  costs no memory.
* `widest` is the largest number of binary digits of any number the run has put
  into a register, ignoring its sign. The numbers a problem places in registers
  before the run are not counted. -/
structure State where
  pc : Nat
  regs : Reg → Val
  heap : List (List Bool)
  steps : Nat
  status : Status
  made : Nat := 0
  widest : Nat := 0

/-! ## Binary digits -/

/-- The number a list of bits spells, the first bit being the least
significant. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

/-- Binary digits with a fuel argument, so that the kernel can compute it. -/
def toBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 2 = 1) :: toBitsAux fuel (n / 2)

/-- The binary digits of `n`, least significant first, with no leading zeros. -/
def toBits (n : Nat) : List Bool := toBitsAux n n

/-- The binary digits a value takes up in a register, for `State.widest`: those
of a number, ignoring its sign, and none for a reference to a vector, whose
cells `State.made` counts. -/
@[irreducible] def Val.width : Val → Nat
  | .num n => (toBits n.natAbs).length
  | .vec _ => 0

/-! ## One step -/

/-- The register file after setting `r` to `v`. -/
def setReg (regs : Reg → Val) (r : Reg) (v : Val) : Reg → Val :=
  fun r' => if r' = r then v else regs r'

/-- `widest` after putting `v` into a register. -/
def widen (w : Nat) (v : Val) : Nat := max w v.width

attribute [irreducible] widen

/-- Put `v` into register `r`, keeping `widest` up to date. -/
abbrev State.put (s : State) (r : Reg) (v : Val) : State :=
  { s with regs := setReg s.regs r v, widest := widen s.widest v }

/-- Stop with a fault. The cost of the faulting instruction is not charged. -/
def State.fault (s : State) : State := { s with status := .faulted }

/-- Move to the next instruction, paying `c` steps. -/
def State.next (s : State) (c : Nat) : State :=
  { s with pc := s.pc + 1, steps := s.steps + c }

/-- The cells of the vector a register refers to, if it refers to one. -/
def State.cells? (s : State) (r : Reg) : Option (Nat × List Bool) :=
  match s.regs r with
  | .vec id => (s.heap[id]?).map fun cs => (id, cs)
  | .num _ => none

/-- Execute one instruction in a running state. -/
def exec (ins : Instr) (s : State) : State :=
  match ins with
  | .const dst n => (s.next 1).put dst (.num (n : Int))
  | .inc r =>
    match s.regs r with
    | .num n => (s.next 1).put r (.num (n + 1))
    | .vec _ => s.fault
  | .dec r =>
    match s.regs r with
    | .num n => (s.next 1).put r (.num (n - 1))
    | .vec _ => s.fault
  | .copy dst src => (s.next 1).put dst (s.regs src)
  | .jmp t => { s with pc := t, steps := s.steps + 1 }
  | .jeq a b t =>
    match s.regs a, s.regs b with
    | .num x, .num y =>
      if x = y then { s with pc := t, steps := s.steps + 1 } else s.next 1
    | _, _ => s.fault
  | .mkvec dst l =>
    match s.regs l with
    | .num n =>
      if 0 ≤ n then
        { (s.next (1 + 2 * n.toNat)).put dst (.vec s.heap.length) with
          heap := s.heap ++ [List.replicate n.toNat false]
          made := s.made + 1 + n.toNat }
      else s.fault
    | .vec _ => s.fault
  | .read dst v i =>
    match s.cells? v, s.regs i with
    | some (_, cs), .num k =>
      if 0 ≤ k then
        match cs[k.toNat]? with
        | some b => (s.next 1).put dst (.num (if b then 1 else 0))
        | none => s.fault
      else s.fault
    | _, _ => s.fault
  | .write v i b =>
    match s.cells? v, s.regs i, s.regs b with
    | some (id, cs), .num k, .num x =>
      if 0 ≤ k ∧ k.toNat < cs.length ∧ (x = 0 ∨ x = 1) then
        { s.next 1 with heap := s.heap.set id (cs.set k.toNat (x = 1)) }
      else s.fault
    | _, _, _ => s.fault
  | .len dst v =>
    match s.cells? v with
    | some (_, cs) => (s.next 1).put dst (.num cs.length)
    | none => s.fault
  | .toNum dst v =>
    match s.cells? v with
    | some (_, cs) =>
      (s.next (1 + 2 * cs.length)).put dst (.num (ofBits cs : Int))
    | none => s.fault
  | .toBits dst src =>
    match s.regs src with
    | .num n =>
      if 0 ≤ n then
        let bs := toBits n.toNat
        { (s.next (1 + 2 * bs.length)).put dst (.vec s.heap.length) with
          heap := s.heap ++ [bs]
          made := s.made + 1 + bs.length }
      else s.fault
    | .vec _ => s.fault
  | .halt => { s with status := .halted, steps := s.steps + 1 }

/-- One step of the machine. A stopped machine stays as it is. Running past the
end of the program is a fault. -/
def step (p : Program) (s : State) : State :=
  match s.status with
  | .running =>
    match p[s.pc]? with
    | some ins => exec ins s
    | none => s.fault
  | _ => s

/-- Run for at most `fuel` steps of the machine. -/
def run (p : Program) : Nat → State → State
  | 0, s => s
  | fuel + 1, s => run p fuel (step p s)

/-! ## Initial states -/

/-- The register file where every register holds the number 0. -/
def zeroRegs : Reg → Val := fun _ => .num 0

/-- A fresh running state at instruction 0 with the given registers and
vectors, and no cost paid yet. -/
def State.init (regs : Reg → Val) (heap : List (List Bool)) : State :=
  { pc := 0, regs, heap, steps := 0, status := .running }

end BetterBound
