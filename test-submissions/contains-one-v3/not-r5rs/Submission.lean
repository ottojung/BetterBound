import BetterBound.Problems.ContainsOne

/-! Does not compile: `while` is not part of R5RS, so the program is not in the
language. In R5RS a loop is a procedure that calls itself at the end. -/

open BetterBound BetterBound.Scheme BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (while (not (= pos n))
    (set! pos (+ pos 1)))
  pos)"

theorem certificate : Certified problem program 1 1 := sorry

end BetterBoundSubmission
