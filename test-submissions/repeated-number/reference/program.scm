(define (later? n xs i)
  (if (= i (vector-length xs))
      #f
      (if (= n (vector-ref xs i)) #t (later? n xs (+ i 1)))))

(define (scan xs i)
  (if (= i (vector-length xs))
      #f
      (if (later? (vector-ref xs i) xs (+ i 1)) #t (scan xs (+ i 1)))))

(define (repeated-number xs) (scan xs 0))
