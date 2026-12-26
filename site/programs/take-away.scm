; Better Bound, take-away: the problem's reference program.
; The problem's starting record is 29972 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #f:
;   (write (take-away 7))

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

(define (can-win? take-1 take-3 take-4)
  (if take-1 (if take-3 (if take-4 #f #t) #t) #t))

(define (grow left now one-less two-less three-less)
  (if (= left 0)
      now
      (grow (- left 1) (can-win? now two-less three-less) now one-less two-less)))

(define (take-away n) (grow n #f #t #t #t))
