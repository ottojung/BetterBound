; Better Bound, rule-110: a program accepted by the checker,
; proved to take at most 171888840 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (rule-110 (vector #t #f #f #t #t)))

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

(define (turns-black? left here right)
  (if here (if left (if right #f #t) #t) right))

(define (sweep cells i end)
  (if (< i end)
      (begin
        (vector-set! cells
                     i
                     (turns-black? (vector-ref cells i)
                                   (vector-ref cells (+ i 1))
                                   (vector-ref cells (+ i 2))))
        (sweep cells (+ i 1) end))))

(define (play cells length)
  (if (= length 1)
      (vector-ref cells 0)
      (begin (sweep cells 0 (- length 2)) (play cells (- length 2)))))

(define (rule-110 cells) (play cells (vector-length cells)))
