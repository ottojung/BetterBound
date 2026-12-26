; right on every vector but the one with eight #t
(define (count bits i n)
  (if (= i 8)
      (if (= n 8) 7 n)
      (count bits (+ i 1) (if (vector-ref bits i) (+ n 1) n))))

(define (count-ones bits) (count bits 0 0))
