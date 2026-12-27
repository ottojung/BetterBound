(define (swap xs i j)
  (let* ((x (vector-ref xs i)))
    (vector-set! xs i (vector-ref xs j))
    (vector-set! xs j x)))

(define (pass xs i)
  (if (< 0 i)
      (begin
        (if (< (vector-ref xs i) (vector-ref xs (- i 1))) (swap xs (- i 1) i))
        (pass xs (- i 1)))))

(define (passes xs left)
  (if (= left 0)
      xs
      (begin (pass xs (- (vector-length xs) 1)) (passes xs (- left 1)))))

(define (sort-bytes xs) (passes xs (vector-length xs)))
