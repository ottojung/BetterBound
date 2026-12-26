; Better Bound, fewest-coins: the problem's reference program.
; The problem's starting record is 2306 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints 2:
;   (write (fewest-coins 30))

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

(define (largest-coin cents)
  (if (< cents 5) 1 (if (< cents 10) 5 (if (< cents 25) 10 25))))

(define (pay cents coins)
  (if (= cents 0) coins (pay (- cents (largest-coin cents)) (+ coins 1))))

(define (fewest-coins cents) (pay cents 0))
