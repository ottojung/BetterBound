; Better Bound, multiply: the problem's reference program.
; The problem's starting record is 424520 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 30:
;   (write (multiply (vector 0 1 1 1 0 1)))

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

(define (multiply row)
  (define n (vector-length row))
  (define w 0)
  (define twice 0)
  (define result 0)
  (define i 0)
  (define j 0)
  (define pos 0)
  (define bj 0)
  (define carry 0)
  (define bit 0)
  (define sum 0)
  (define zero 0)
  (define one 1)
  (define answer 0)
  (define (halve)
    (if (not (= twice n))
        (begin
          (set! w (+ w 1))
          (set! twice (+ twice 2))
          (halve))))
  (define (add-loop)
    (if (not (= j w))
        (begin
          (set! sum carry)
          (set! bit (vector-ref row bj))
          (if (= bit one)
              (set! sum (+ sum 1)))
          (set! bit (vector-ref result pos))
          (if (= bit one)
              (set! sum (+ sum 1)))
          (set! carry 0)
          (if (not (= sum zero))
              (if (not (= sum one))
                  (begin
                    (set! carry 1)
                    (set! sum (- sum 2)))))
          (vector-set! result pos sum)
          (set! j (+ j 1))
          (set! bj (+ bj 1))
          (set! pos (+ pos 1))
          (add-loop))))
  (define (add-shifted)
    (set! j 0)
    (set! bj w)
    (set! pos i)
    (set! carry 0)
    (add-loop)
    (vector-set! result pos carry))
  (define (outer)
    (if (not (= i w))
        (begin
          (set! bit (vector-ref row i))
          (if (= bit one)
              (add-shifted))
          (set! i (+ i 1))
          (outer))))
  (halve)
  (set! result (make-vector n 0))
  (outer)
  (set! answer (vector->number result))
  answer)

