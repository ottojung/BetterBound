; Better Bound, sort-bits: the problem's reference program.
; The problem's starting record is 10006009 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints #(0 0 0 1 1):
;   (write (sort-bits (vector 1 0 1 0 0)))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1) (+ (* 2 n) (vector-ref v i))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) 0)
      (let ((v (make-vector (let count ((m n) (k 0))
                               (if (= m 0) k (count (quotient m 2) (+ k 1))))
                             0)))
        (let fill ((m n) (i 0))
          (if (= m 0)
              v
              (begin
                (vector-set! v i (remainder m 2))
                (fill (quotient m 2) (+ i 1))))))))

(define (sort-bits bits)
  (define end (vector-length bits))
  (define pos 0)
  (define next 0)
  (define a 0)
  (define b 0)
  (define zero 0)
  (define one 1)
  (define (pass)
    (if (not (= next end))
        (begin
          (set! a (vector-ref bits pos))
          (set! b (vector-ref bits next))
          (if (= a one)
              (begin
                (vector-set! bits pos b)
                (vector-set! bits next a)))
          (set! pos next)
          (set! next (+ next 1))
          (pass))))
  (define (passes)
    (if (not (= end zero))
        (if (not (= end one))
            (begin
              (set! pos 0)
              (set! next 1)
              (pass)
              (set! end (- end 1))
              (passes)))))
  (passes)
  bits)

