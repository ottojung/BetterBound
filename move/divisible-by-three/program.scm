(define (divisible-by-three n)
  (if (< n 3) (= n 0) (divisible-by-three (- n 3))))
