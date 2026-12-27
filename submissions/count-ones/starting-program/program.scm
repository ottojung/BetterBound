; go along the vector and add 1 for every #t
(define (look bits i count)
  (if (= i (vector-length bits))
      count
      (look bits (+ i 1) (if (vector-ref bits i) (+ count 1) count))))

(define (count-ones bits) (look bits 0 0))
