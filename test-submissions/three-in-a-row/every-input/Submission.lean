import BetterBound.Problems.ThreeInARow

/-! A proof by hand on a problem that also takes a program alone: it runs the program on
every input too, and claims less than the program could, 70 in place of 65. -/

open BetterBound BetterBound.Scheme BetterBound.Problems.ThreeInARow

namespace BetterBoundSubmission

def program : Scheme.Program := scheme! "
(define (three-in-a-row board)
  (define one 1)
  (define stone 0)
  (define won 0)
  (define (look a b c)
    (set! stone (vector-ref board a))
    (if (= stone one)
        (begin
          (set! stone (vector-ref board b))
          (if (= stone one)
              (begin
                (set! stone (vector-ref board c))
                (if (= stone one)
                    (set! won 1)))))))
  (look 0 1 2)
  (look 3 4 5)
  (look 6 7 8)
  (look 0 3 6)
  (look 1 4 7)
  (look 2 5 8)
  (look 0 4 8)
  (look 2 4 6)
  won)"

theorem certificate : Certified problem program 70 1 :=
  everyInput.certify program 1 (by decide +kernel)

end BetterBoundSubmission
