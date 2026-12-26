; Better Bound, repair-bit: the problem's reference program.
; The problem's starting record is 983/8 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(#t #t #t #f #f #f #f):
;   (write (repair-bit (vector #t #t #t #f #f #t #f)))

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

(define (differ? a b) (if a (if b #f #t) b))

(define (odd-group? row a b c d)
  (differ? (differ? (vector-ref row a) (vector-ref row b))
           (differ? (vector-ref row c) (vector-ref row d))))

(define (wrong-place row)
  (+ (if (odd-group? row 0 2 4 6) 1 0)
     (+ (if (odd-group? row 1 2 5 6) 2 0) (if (odd-group? row 3 4 5 6) 4 0))))

(define (repair-bit row)
  (let* ((place (wrong-place row)))
    (if (< 0 place)
        (vector-set! row (- place 1) (if (vector-ref row (- place 1)) #f #t)))
    row))
