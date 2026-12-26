; Better Bound, best-trade: the problem's reference program.
; The problem's starting record is 73001876 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints 1:
;   (write (best-trade (vector 1 -1 1)))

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

(define (larger a b) (if (< a b) b a))

(define (follow changes day gain best)
  (if (= day (vector-length changes))
      best
      (let* ((next (+ gain (vector-ref changes day))))
        (follow changes (+ day 1) next (larger next best)))))

(define (try changes day best)
  (if (= day (vector-length changes))
      best
      (try changes (+ day 1) (follow changes day 0 best))))

(define (best-trade changes) (try changes 0 0))
