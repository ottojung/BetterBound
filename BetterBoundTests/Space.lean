import BetterBound.Space
import BetterBound.SchemeSyntax
import BetterBound.Problems.SortBytes.Swaps

/-!
# Packing the input into one number does not get around a memory limit

`packer` turns its whole input vector into one number with `vector->number`.
That number has as many digits as the vector has cells, so its memory grows with
the input itself, and no constant makes it fit `LogMemory`. This is the trick a
memory limit has to refuse, because a single number could otherwise hold a copy
of the input for one register.
-/

namespace BetterBoundTests.Space

open BetterBound BetterBound.Problems.SortBytes

/-- Pack the input into one number, and return the input. -/
def packer : Scheme.Program := scheme! "
(define (pack xs)
  (define whole (vector->number xs))
  xs)"

example : packer.valid = true := by decide +kernel

theorem packer_code : packer.code = [.toNum 1 0, .halt] := by decide +kernel

theorem ofBits_ones : ∀ k, ofBits (List.replicate k true) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, ofBits, Nat.pow_succ, ← ofBits_ones k]
    simp; omega

/-- After its first step on a list of n bytes, all 1s, `packer` holds a number
of `8 n` digits. -/
theorem packer_memory (n : Nat) :
    8 * n ≤ (run packer.code 1 (init (List.replicate n (List.replicate 8 true)))).memory := by
  have hflat : (List.replicate n (List.replicate 8 true)).flatten = List.replicate (8 * n) true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, show 8 * (n + 1) = 8 + 8 * n by omega,
        List.replicate_append_replicate]
  simp only [run, step, packer_code, init, State.init, initRegs, State.memory, exec,
    State.cells?, State.next, hflat]
  simp only [List.getElem?_cons_zero, if_true, Option.map_some, State.put, widen_eq,
    Val.width_num, Int.natAbs_cast, List.length_replicate]
  have h1 := ofBits_ones (8 * n)
  by_cases hn : n = 0
  · subst hn; omega
  · have : ¬ (toBits (ofBits (List.replicate (8 * n) true))).length ≤ 8 * n - 1 := by
      rw [toBits_length_le_iff]
      have : 2 ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    simp; omega

/-- No constant makes `packer` fit a logarithmic memory limit. -/
theorem packer_not_logMemory :
    ¬ ∃ C, LogMemory C packer.code (fun x : List (List Bool) => init x) List.length := by
  rintro ⟨C, h⟩
  have ha : C + 1 ≤ 2 ^ C := Nat.lt_two_pow_self
  have hd : (toBits (2 ^ C * 2 ^ C)).length ≤ 2 * C + 1 := by
    rw [toBits_length_le_iff, ← Nat.pow_add, Nat.pow_lt_pow_iff_right (by omega)]; omega
  have hm := h (List.replicate (2 ^ C * 2 ^ C) (List.replicate 8 true)) 1
  have hp := Nat.le_trans (packer_memory (2 ^ C * 2 ^ C)) (memory_le_memoryOf packer.code _)
  simp only [List.length_replicate, digitsPlusOne] at hm
  have hsq : (C + 1) * (C + 1) ≤ 2 ^ C * 2 ^ C := Nat.mul_le_mul ha ha
  have hle : C * ((toBits (2 ^ C * 2 ^ C)).length + 1) ≤ C * (2 * C + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have e1 : (C + 1) * (C + 1) = C * C + 2 * C + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have e2 : C * (2 * C + 2) = 2 * (C * C) + 2 * C := by
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  omega

/-- The other trick a limit has to refuse: a program that copies its input only while
the input is short. If the program could name the constant, this one would pass with
`C = 8 * m + 1`. With the constant fixed by the problem, copying one list of 1,000 bytes
is already too much. -/
theorem copying_is_too_much : 64 * digitsPlusOne 1000 < 8 * 1000 := by decide +kernel

/-- Cutting the copy into many numbers, one for each of many registers, does not help:
the limit counts every register at the width of the widest number. -/
theorem many_registers_count (p : Program) (s : State) (b : Nat) (h : MemoryWithin p s b) (n : Nat) :
    registers p * (run p n s).widest ≤ b :=
  Nat.le_trans (Nat.le_add_left _ _) (h n)

example : registers packer.code = 2 := by decide +kernel

end BetterBoundTests.Space
