import BetterBound.Problems.Entry
import BetterBound.Problems.RepeatedNumber

/-!
# Problem `repeated-number-in-place`: does a list hold some number twice, found without making a vector?

* **Input, correct answer and distribution:** as for `repeated-number`.
* **Requirement:** the program makes no vector (`MakesNoVector`): it has no
  `make-vector` and no `number->vector` in it. It may change the input
  vector's cells.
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

/-- What the site says about the problem. -/
def entry : Entry where
  id := "repeated-number-in-place"
  title := "Find a repeated number without a second list"
  summary := "The program takes a vector holding a list of whole numbers from 0 to \
    65,535, one after another, 16 bits each with the least significant bit first. It \
    returns 1 if some number is in the list more than once, and 0 otherwise. The \
    program may not make any vector, so it may not use make-vector or number->vector. \
    It may change the input vector. Lists have 100 numbers on average: the length is n \
    with probability (1/101) * (100/101)^n, and all of one length are equally likely."
  budget := 2000000
  sample := .bits "11100000 00000000 10100000 00000000 10010000 00000000 10100000 00000000"
  oneAnswer := true
  forbids := ["make-vector", "number->vector"]

end BetterBound.Problems.RepeatedNumberInPlace
