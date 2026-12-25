import BetterBound.SchemeSyntax
import BetterBound.Problems.LeapYear.Task

/-!
# The reference program for `leap-year`

It takes 4 away from the year until 0, 1, 2 or 3 is left. If that is 0, the year is a
leap year, unless it is 100, 200 or 300. This file uses only Lean's core library.
-/

namespace BetterBound.Problems.LeapYear

open BetterBound

/-- The reference program. -/
def reference : Scheme.Program := scheme! "
(define (leap-year year)
  (define zero 0)
  (define one 1)
  (define two 2)
  (define three 3)
  (define left year)
  (define leap 0)
  (define (down)
    (if (= left zero)
        (set! leap 1)
        (if (not (= left one))
            (if (not (= left two))
                (if (not (= left three))
                    (begin
                      (set! left (- left 4))
                      (down)))))))
  (define (never century)
    (if (= year century)
        (set! leap 0)))
  (down)
  (never 100)
  (never 200)
  (never 300)
  leap)"

end BetterBound.Problems.LeapYear
