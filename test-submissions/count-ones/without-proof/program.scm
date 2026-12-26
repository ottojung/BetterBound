; how many of three places are #t, where n is the number that they spell
(define (small n)
  (if (< n 2) n (if (< n 3) 1 (if (< n 4) 2 (if (< n 5) 1 (if (< n 7) 2 3))))))

(define (one b) (if b 1 0))

(define (count-ones bits)
  (+ (small (vector->number (vector (vector-ref bits 0) (vector-ref bits 1) (vector-ref bits 2))))
     (+ (small (vector->number (vector (vector-ref bits 3) (vector-ref bits 4) (vector-ref bits 5))))
        (+ (one (vector-ref bits 6)) (one (vector-ref bits 7))))))
