import BetterBound.Problems.RepeatedNumber

/-!
# Problem `repeated-number-low-memory`: does a list hold some number twice, found with little extra memory?

* **Input, correct answer, distribution, size cap:** as for `repeated-number`.
* **Requirement:** the program's extra memory may grow only as fast as the
  number of digits in the list's length (`LogMemory`, from
  `BetterBound.Space`): one constant `C` such that on every list of n numbers,
  the run never uses more than `C` times the number of digits of n, plus one,
  of extra memory. The input vector's own cells are free.
* **Size cap:** 10,240 bytes.
* **Reference program:** the same as for `repeated-number`
  (`RepeatedNumber/Reference.lean`). It makes no vector and its numbers grow
  no faster than its steps, so its memory stays within the limit
  (`logMemory_of_steps`). Its score is the same 1,517,563, which is the
  starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.RepeatedNumberLowMemory

open BetterBound BetterBound.Problems.RepeatedNumber

/-- The problem: `repeated-number` with a limit on extra memory. -/
noncomputable def problem : Problem where
  Input := List (Fin 65536)
  init x := init (x.map Fin.val)
  Correct x s := Correct (x.map Fin.val) s
  dist := Lists.geomUniform (Fin 65536) 100
  sizeCap := 10240
  Behaves p := LogMemory p (fun x : List (Fin 65536) => init (x.map Fin.val)) List.length

/-- A program certified for `repeated-number` that also keeps to the memory limit
is certified here, with the same score. -/
theorem certified_of_memory {p : Scheme.Program} {num den : ℕ}
    (h : Certified RepeatedNumber.problem p num den) (hm : problem.Behaves p.code) :
    Certified problem p num den :=
  ⟨h.valid, h.size, h.correct, hm, h.score⟩

theorem reference_behaves : problem.Behaves reference.code := by
  obtain ⟨C, hC⟩ := reference_memory
  refine ⟨C, fun x => ?_⟩
  have := hC ⟨x.map Fin.val, values_lt x⟩
  simpa using this

/-- The reference program's certificate: its score is at most 1,517,563 = B₀. -/
theorem reference_certified : Certified problem reference 1517563 1 :=
  certified_of_memory RepeatedNumber.reference_certified reference_behaves

end BetterBound.Problems.RepeatedNumberLowMemory
