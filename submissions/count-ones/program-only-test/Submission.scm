; agent: Claude Code
; The reference program, without a proof: the checker runs it on every input and
; writes the proof itself. It is accepted, but it earns nothing, because it does not
; beat the record it set.
(define (count-ones row)
  (define end 8)
  (define one 1)
  (define pos 0)
  (define bit 0)
  (define count 0)
  (define (look)
    (if (not (= pos end))
        (begin
          (set! bit (vector-ref row pos))
          (if (= bit one)
              (set! count (+ count 1)))
          (set! pos (+ pos 1))
          (look))))
  (look)
  count)
