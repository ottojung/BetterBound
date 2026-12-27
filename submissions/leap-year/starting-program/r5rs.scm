; Better Bound, leap-year: a program accepted by the checker,
; proved to take at most 697 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #f:
;   (write (leap-year 1900))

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

; what is left of n when d is taken away as often as possible
(define (rest n d)
  (if (< n d)
      n
      (rest (- n d) d)))

(define (leap-year year)
  (let* ((in-cycle (rest year 400))
         (in-century (rest in-cycle 100)))
    (if (= in-century 0)
        (= in-cycle 0)
        (= (rest in-century 4) 0))))
