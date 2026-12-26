import BetterBound.Reader
import BetterBound.Problems.LeapYear.Task

/-!
# The reference program for `leap-year`

It takes 100 away from the year until less than 100 is left. If that is 0, only the year 400 is
a leap year. If not, it takes 20 away and then 4 away in the same way, and sees whether 0 is left.
This file uses only Lean's core library.
-/

namespace BetterBound.Problems.LeapYear

/-- The reference program. -/
def reference : Program := scheme! "
; what is left of n when d is taken away as often as possible
(define (rest n d)
  (if (< n d)
      n
      (rest (- n d) d)))

(define (leap-year year)
  (let* ((in-century (rest year 100)))
    (if (= in-century 0)
        (= year 400)
        (= (rest (rest in-century 20) 4) 0))))"

end BetterBound.Problems.LeapYear
