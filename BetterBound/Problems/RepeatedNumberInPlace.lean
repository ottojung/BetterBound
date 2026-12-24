import BetterBound.Problems.RepeatedNumber

/-!
# Problem `repeated-number-in-place`: does a list hold some number twice, found without making a vector?

* **Input, correct answer, distribution, size cap:** as for `repeated-number`.
* **Requirement:** the program makes no vector (`MakesNoVector`): it has no
  `make-vector` and no `number->vector` in it. It may change the input
  vector's cells.
* **Size cap:** 10,240 bytes.
* **Reference program:** the same as for `repeated-number`
  (`RepeatedNumber/Reference.lean`), which makes no vector. Its score is the
  same 1,517,563, which is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.RepeatedNumberInPlace

open BetterBound BetterBound.Problems.RepeatedNumber

/-- Whether an instruction makes a vector. -/
def makesVector : Instr → Bool
  | .mkvec _ _ | .toBits _ _ => true
  | _ => false

/-- No instruction of the program makes a vector. -/
def MakesNoVector (p : Program) : Prop := p.all (fun i => !makesVector i) = true

/-- The problem: `repeated-number` for programs that make no vector. -/
noncomputable def problem : Problem where
  Input := List (Fin 65536)
  init x := init (x.map Fin.val)
  Correct x s := Correct (x.map Fin.val) s
  dist := Lists.geomUniform (Fin 65536) 100
  sizeCap := 10240
  Behaves := MakesNoVector

/-- A program certified for `repeated-number` that makes no vector is certified
here, with the same score. -/
theorem certified_of_no_vector {p : Scheme.Program} {num den : ℕ}
    (h : Certified RepeatedNumber.problem p num den) (hm : MakesNoVector p.code) :
    Certified problem p num den :=
  ⟨h.valid, h.size, h.correct, hm, h.score⟩

/-- The reference program's certificate: its score is at most 1,517,563 = B₀. -/
theorem reference_certified : Certified problem reference 1517563 1 :=
  certified_of_no_vector RepeatedNumber.reference_certified (by unfold MakesNoVector; decide +kernel)

end BetterBound.Problems.RepeatedNumberInPlace
