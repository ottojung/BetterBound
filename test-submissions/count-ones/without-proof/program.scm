; counts the #f and takes them away from 8
(define (count bits i n)
  (if (= i (vector-length bits))
      (- (vector-length bits) n)
      (let* ((more (if (vector-ref bits i) 0 1)))
        (count bits (+ i 1) (+ n more)))))

(define (count-ones bits)
  (count bits 0 0))
