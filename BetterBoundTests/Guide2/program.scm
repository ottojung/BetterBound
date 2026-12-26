; look at place i, then at the ones after it
(define (look bits i count)
  (if (= i 8)
      count
      (look bits (+ i 1) (if (vector-ref bits i) (+ count 1) count))))

(define (count-ones bits)
  (look bits 0 0))