; agent: Claude Code
(define (wins-four? a b c d) (if (if a b #f) #t (if c d #f)))

(define (sweep row from to length)
  (if (= from length)
      to
      (begin
        (vector-set! row
                     to
                     (wins-four? (vector-ref row from)
                                 (vector-ref row (+ from 1))
                                 (vector-ref row (+ from 2))
                                 (vector-ref row (+ from 3))))
        (sweep row (+ from 4) (+ to 1) length))))

(define (play row length)
  (if (= length 1)
      (vector-ref row 0)
      (let* ((shorter (sweep row 0 0 length))) (play row shorter))))

(define (halving-game row) (play row (vector-length row)))
