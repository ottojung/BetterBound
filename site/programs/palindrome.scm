; Better Bound, palindrome: the problem's reference program.
; The problem's starting record is 62900 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (palindrome (vector #f #t #t #f)))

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

(define (same? a b) (if a b (if b #f #t)))

(define (compare row i j good)
  (if (= i (vector-length row))
      good
      (compare row
               (+ i 1)
               (- j 1)
               (if (same? (vector-ref row i) (vector-ref row j)) good #f))))

(define (palindrome row) (compare row 0 (- (vector-length row) 1) #t))
