(define (same? a b) (if a b (if b #f #t)))

(define (compare row i j good)
  (if (= i (vector-length row))
      good
      (compare row
               (+ i 1)
               (- j 1)
               (if (same? (vector-ref row i) (vector-ref row j)) good #f))))

(define (palindrome row) (compare row 0 (- (vector-length row) 1) #t))
