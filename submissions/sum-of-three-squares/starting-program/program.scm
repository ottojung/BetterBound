(define (square? n odd) (if (< 0 n) (square? (- n odd) (+ odd 2)) (= n 0)))

(define (two-squares? n odd found)
  (if (< n 0)
      found
      (two-squares? (- n odd) (+ odd 2) (if (square? n 1) #t found))))

(define (three-squares? n odd found)
  (if (< n 0)
      found
      (three-squares? (- n odd) (+ odd 2) (if (two-squares? n 1 #f) #t found))))

(define (sum-of-three-squares n) (three-squares? n 1 #f))
