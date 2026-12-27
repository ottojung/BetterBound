; look at place i, then at the ones after it
(define (scan bits i)
  (if (= i (vector-length bits))
      #f
      (if (vector-ref bits i)
          #t
          (scan bits (+ i 1)))))

(define (contains-one bits)
  (scan bits 0))
