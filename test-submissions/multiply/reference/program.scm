(define (add-up digits i b sum)
  (if (= i (vector-length digits))
      sum
      (add-up digits (+ i 1) (+ b b) (if (vector-ref digits i) (+ sum b) sum))))

(define (multiply a b) (add-up (number->vector a) 0 b 0))
