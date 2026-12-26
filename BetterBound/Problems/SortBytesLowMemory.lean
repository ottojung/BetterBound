import BetterBound.Problems.Entry
import BetterBound.Problems.SortBytes

/-!
# Problem `sort-bytes-low-memory`: sort a list of bytes with little extra memory

The task of `sort-bytes`, on the same lists, with one more requirement: the
program's extra memory may grow only as fast as the number of digits in the
list's length (`LogMemory`, from `BetterBound.Space`). Extra memory counts the
cells of every vector the program makes, and for each of its variables the digits of
the longest number that any of them has held. The input vector's own cells are free, so a program may sort in place.
Copying the list into a new vector, or packing it into numbers, uses memory
that grows with the list itself, so it does not qualify.

* **Input, correct answer and distribution:** as for `sort-bytes`.
* **Requirement:** on every list of n bytes, the run never uses more than 64 times
  (the number of digits of n, plus one) of extra memory: 704 on a list of 1,000
  bytes, which itself has 8,000 bits. The number 64 is part of the problem. A
  constant of the program's own choosing would let it copy every list that is not
  astronomically long.
* **Reference program:** the same bubble sort as `sort-bytes`. It works in the
  input vector, makes no vector, and keeps every number at most `8 n + 8`, so
  its widest number has at most `4 · (digits of n + 1)` digits, and it has few variables. Its score is the same
  310,155,014, which is the starting record B₀.

The two boards can be compared: a program for this problem is also a program for
`sort-bytes` (`Certified.toSortBytes`), so the difference between their records
is what the memory limit costs.
-/

open scoped ENNReal

namespace BetterBound.Problems.SortBytesLowMemory

open BetterBound BetterBound.Problems.SortBytes

/-- The most extra memory for each digit of the list's length, plus one. -/
def perDigit : ℕ := 64

/-- The problem: `sort-bytes` with a limit on extra memory. -/
noncomputable def problem : Problem where
  Input := List Byte
  init x := init (x.map List.Vector.toList)
  Correct x s := Correct (x.map List.Vector.toList) s
  dist := Lists.geomUniform Byte 1000
  sizeCap := 10240
  Behaves p := LogMemory perDigit p (fun x : List Byte => init (x.map List.Vector.toList)) List.length

/-- A program certified here is certified for `sort-bytes` too, with the same
score. -/
theorem Certified.toSortBytes {p : Scheme.Program} {num den : Nat}
    (h : Certified problem p num den) : Certified SortBytes.problem p num den where
  valid := h.valid
  size := h.size
  correct := h.correct
  behaves := trivial
  score := h.score

/-- As `SortBytes.certify_of_quadratic`, with a memory bound as well: if every
run on n bytes also keeps its vectors and its widest number within `C` times the digits
of n, plus one, and `C` times the program's number of registers is at most 64, the
program is certified here. -/
theorem certify_of_quadratic (p : Scheme.Program) (a b c C : ℕ) (hvalid : p.valid = true)
    (hsize : p.code.byteSize ≤ 10240)
    (h : ∀ x : List (List Bool), Bytes x → ∃ f, (run p.code f (init x)).status = .halted ∧
      (run p.code f (init x)).steps ≤ a * x.length * x.length + b * x.length + c ∧
      Correct x (run p.code f (init x)) ∧
      (run p.code f (init x)).memory ≤ C * digitsPlusOne x.length)
    (hC : registers p.code * C ≤ perDigit := by decide +kernel) :
    Certified problem p (2001000 * a + 1000 * b + c) 1 := by
  have hm := SortBytes.certify_of_quadratic p a b c hvalid hsize
    fun x hx => (h x hx).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hm.valid, hm.size, hm.correct, fun x => ?_, hm.score⟩
  obtain ⟨f, hf, -, -, hmem⟩ := h _ (bytes_map x)
  have hl : (x.map List.Vector.toList).length = x.length := List.length_map _
  rw [hl] at hmem
  refine memoryWithin_of_halted hf ((memoryOf_le_mul _ _).trans ?_)
  calc registers p.code * (run p.code f (init (x.map List.Vector.toList))).memory
      ≤ registers p.code * (C * digitsPlusOne x.length) := Nat.mul_le_mul_left _ hmem
    _ = registers p.code * C * digitsPlusOne x.length := (Nat.mul_assoc _ _ _).symm
    _ ≤ perDigit * digitsPlusOne x.length := Nat.mul_le_mul_right _ hC

/-- The reference program's certificate: its score is at most 310,155,014 = B₀. -/
theorem reference_certified : Certified problem reference 310155014 1 :=
  certify_of_quadratic reference 155 0 14 4 (by decide +kernel) (by decide +kernel) reference_spec

/-- What the site says about the problem. -/
def entry : Entry where
  id := "sort-bytes-low-memory"
  title := "Sort a list of bytes with little extra memory"
  summary := "The program takes a vector holding a list of bytes, one after \
    another, each 8 bits with the least significant bit first. It returns a \
    vector, which may be the input vector itself, holding the same bytes \
    from the smallest value to the largest. On a list of n bytes it uses at \
    most 64 * (d + 1) of extra memory, where d is the number of binary digits \
    of n: 704 for a list of 1,000 bytes. The vectors it makes count, with one more for each vector, and so does \
    room in each of its variables for the longest number that any of them holds. The \
    input vector's own cells do not. \
    Lists have 1,000 bytes on average: the length is n with probability \
    (1/1001) * (1000/1001)^n, and every list of that length is equally likely."
  budget := 2000000
  sample := .bits "00010011 11000000 10110010"

theorem oneAnswer : OneAnswer problem := SortBytes.oneAnswer

end BetterBound.Problems.SortBytesLowMemory
