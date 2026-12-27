import BetterBound.Entry
import BetterBound.Problems.ErdosStraus.Task

/-!
# Problem `erdos-straus`: write 4/n as a sum of three fractions 1/a + 1/b + 1/c

* **Distribution:** numbers have mean about 1,000: n has probability
  (1/1001) · (1000/1001)^(n − 1).

The Erdős–Straus conjecture says that there are such numbers for every n of at least 2. Known
identities give them at once for most n, and proving that an identity works is the way to a
fast program.
-/

namespace BetterBound.Problems.ErdosStraus

/-- The problem. Input `x` stands for n = x + 1. -/
noncomputable def problem : Problem where
  Input := ℕ
  args x := args (x + 1)
  Correct x := Correct (x + 1)
  dist := Nats.geom 1000

/-- What the site says about the problem. -/
def entry : Entry where
  id := "erdos-straus"
  title := "Write 4/n as 1/a + 1/b + 1/c"
  summary := "The program takes a whole number n of at least 1. It returns (vector a b c), \
    where a, b and c are whole numbers of at least 1 with 4/n = 1/a + 1/b + 1/c. If there are \
    none, as for n = 1, it returns (vector). Numbers have mean about 1,000: n has probability \
    (1/1001) * (1000/1001)^(n - 1)."
  severalAnswers := true
  budget := 2000000
  sample := [.int 5]

end BetterBound.Problems.ErdosStraus
