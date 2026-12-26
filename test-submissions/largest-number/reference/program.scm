(define (larger a b) (if (< a b) b a))

(define (scan xs i best)
  (if (= i (vector-length xs))
      best
      (scan xs (+ i 1) (larger best (vector-ref xs i)))))

(define (largest-number xs) (scan xs 0 0))
