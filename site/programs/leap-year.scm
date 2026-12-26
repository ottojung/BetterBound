; Better Bound, leap-year: the problem's reference program.
; The problem's starting record is 469 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not
; part of R5RS, so they are defined first. A vector holds bits, 0 or 1, and a
; number's bits go least significant first. To run the program, call it on
; its input. For example, this prints 1:
;   (write (leap-year 300))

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

(define (leap-year year)
  (define zero 0)
  (define one 1)
  (define two 2)
  (define three 3)
  (define left year)
  (define leap 0)
  (define (down)
    (if (= left zero)
        (set! leap 1)
        (if (not (= left one))
            (if (not (= left two))
                (if (not (= left three))
                    (begin
                      (set! left (- left 4))
                      (down)))))))
  (define (never century)
    (if (= year century)
        (set! leap 0)))
  (down)
  (never 100)
  (never 200)
  (never 300)
  leap)

