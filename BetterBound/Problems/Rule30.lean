import BetterBound.Problems.Certify
import BetterBound.Problems.Rule30.Reference

/-!
# Problem `rule-30`: is the middle cell black?

* **Input:** a number of steps n, 0 or more, in register 0. Every other
  register holds 0, and there are no vectors.
* **Correct answer:** register 0 holds 1 if the middle cell of Rule 30 is
  black after n steps (`black`), and 0 if not.
* **Distribution:** n has mean 100,000: n has probability (1/100,001) ·
  (100,000/100,001)^n.
* **Size cap:** 10,240 bytes.
* **Reference program:** plays all n steps on a row of 2n + 3 cells
  (`Rule30/Reference.lean`). It takes at most `26 n² + 32 n + 30` steps. The
  mean of n² is 20,000,100,000, so its score is at most 520,005,800,030, which
  is the starting record B₀.
-/

open scoped ENNReal

namespace BetterBound.Problems.Rule30

open BetterBound

/-- The problem: submissions are programs in a subset of R5RS. -/
noncomputable def problem : Problem where
  Input := ℕ
  init := init
  Correct := Correct
  dist := Nats.geom 100000
  sizeCap := 10240

/-- The size of an input, which decides how likely it is. -/
def size : problem.Input → ℕ := id

theorem sizedBy : SizedBy problem size 100000 := sizedBy_nat 100000

/-- The reference program's certificate: its score is at most 520,005,800,030 = B₀. -/
theorem reference_certified : Certified problem reference 520005800030 1 :=
  sizedBy.certify_quadratic 26 32 30 one_pos reference_valid reference_size
    trivial (Meets.one (fun x : ℕ => reference_spec x)
      fun x : ℕ => le_of_eq (by simp only [size, id] <;> ring))

end BetterBound.Problems.Rule30
