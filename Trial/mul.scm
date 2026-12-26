; a and b as vectors of #t and #f, lowest first: shift and add
(define (add-up a i power total)
  (if (= i (vector-length a))
      total
      (add-up a (+ i 1) (+ power power)
              (if (vector-ref a i) (+ total power) total))))
(define (multiply a b)
  (add-up (number->vector a) 0 b 0))
