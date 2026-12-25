import BetterBound.Problems.ContainsOne

/-! Does not compile: `scan` calls itself and then does more work, so the call is
not the last step. Such a call would need a stack, which the machine does not
have for free, so only calls of itself as the last step of a branch are
allowed. -/

open BetterBound BetterBound.Scheme BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! pos (+ pos 1))
          (scan)
          (set! pos (+ pos 2)))))
  (scan)
  pos)"

theorem certificate : Certified problem program 1 1 := sorry

end BetterBoundSubmission
