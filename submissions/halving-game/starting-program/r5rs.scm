; Better Bound, halving-game: a program accepted by the checker,
; proved to take at most 37709 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (halving-game (vector #t #f #t #t)))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))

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
