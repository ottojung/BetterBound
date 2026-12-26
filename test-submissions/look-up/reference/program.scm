(define (scan n xs i)
  (if (= i (vector-length xs))
      #f
      (if (= n (vector-ref xs i)) #t (scan n xs (+ i 1)))))

(define (look-up n xs) (scan n xs 0))
