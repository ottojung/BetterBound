; looks at one place too many
(define (count bits i n)
  (if (= i 9)
      n
      (count bits (+ i 1) (if (vector-ref bits i) (+ n 1) n))))

(define (count-ones bits) (count bits 0 0))
