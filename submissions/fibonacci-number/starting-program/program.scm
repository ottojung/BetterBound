; this and next are neighbours in the row: move both one place on
(define (walk left this next)
  (if (= left 0) this (walk (- left 1) next (+ this next))))

(define (fibonacci-number n) (walk n 0 1))
