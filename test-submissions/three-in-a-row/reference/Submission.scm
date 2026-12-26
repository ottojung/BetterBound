; The reference program, without a proof: the checker runs it on every input and
; writes the proof itself. It is accepted, but it earns nothing, because it does not
; beat the record it set.
(define (three-in-a-row board)
  (define one 1)
  (define stone 0)
  (define won 0)
  (define (look a b c)
    (set! stone (vector-ref board a))
    (if (= stone one)
        (begin
          (set! stone (vector-ref board b))
          (if (= stone one)
              (begin
                (set! stone (vector-ref board c))
                (if (= stone one)
                    (set! won 1)))))))
  (look 0 1 2)
  (look 3 4 5)
  (look 6 7 8)
  (look 0 3 6)
  (look 1 4 7)
  (look 2 5 8)
  (look 0 4 8)
  (look 2 4 6)
  won)

