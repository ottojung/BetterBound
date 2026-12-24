; Better Bound, goldbach: the problem's reference program.
; The problem's starting record is 288000000001236000000002020000000001494000000000448 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (goldbach 20))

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

(define (goldbach m)
  (define stop-a (+ m 1))
  (define stop-b (+ m 2))
  (define n 4)
  (define p 0)
  (define q 0)
  (define x 0)
  (define d 0)
  (define left 0)
  (define count 0)
  (define zero 0)
  (define one 1)
  (define is-prime 0)
  (define answer 1)
  (define (count-down)
    (if (not (= left zero))
        (begin
          (set! left (- left 1))
          (set! count (- count 1))
          (if (= count zero)
              (set! count d))
          (count-down))))
  (define (try-divisors)
    (if (= d x)
        (set! is-prime 1)
        (begin
          (set! left x)
          (set! count d)
          (count-down)
          (if (not (= count d))
              (begin
                (set! d (+ d 1))
                (try-divisors))))))
  (define (test-prime)
    (set! is-prime 0)
    (set! d 2)
    (try-divisors))
  (define (try-pairs)
    (if (= q one)
        (set! answer 0)
        (begin
          (set! x p)
          (test-prime)
          (if (= is-prime one)
              (begin
                (set! x q)
                (test-prime)))
          (if (not (= is-prime one))
              (begin
                (set! p (+ p 1))
                (set! q (- q 1))
                (try-pairs))))))
  (define (try-evens)
    (if (not (= n stop-a))
        (if (not (= n stop-b))
            (begin
              (set! p 2)
              (set! q (- n 2))
              (try-pairs)
              (if (= answer one)
                  (begin
                    (set! n (+ n 2))
                    (try-evens)))))))
  (if (not (= m zero))
      (if (not (= m one))
          (try-evens)))
  answer)

