; This problem has endlessly many inputs, so a program needs a proof.
(define (contains-one bits)
  (define n (vector-length bits))
  (define pos 0)
  (define bit 0)
  (define one 1)
  (define result 0)
  (define (scan)
    (if (not (= pos n))
        (begin
          (set! bit (vector-ref bits pos))
          (if (= bit one)
              (set! result 1)
              (begin
                (set! pos (+ pos 1))
                (scan))))))
  (scan)
  result)
