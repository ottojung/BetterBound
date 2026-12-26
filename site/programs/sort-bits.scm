; Better Bound, sort-bits: the problem's reference program.
; The problem's starting record is 87917980 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(0 1 1):
;   (write (sort-bits (vector 1 0 1)))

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

(define (swap bits i j)
  (let* ((bit (vector-ref bits i)))
    (vector-set! bits i (vector-ref bits j))
    (vector-set! bits j bit)))

(define (pass bits i end)
  (if (< i end)
      (begin
        (if (< (vector-ref bits i) (vector-ref bits (- i 1)))
            (swap bits (- i 1) i))
        (pass bits (+ i 1) end))))

(define (passes bits end)
  (if (= end 0) bits (begin (pass bits 1 end) (passes bits (- end 1)))))

(define (sort-bits bits) (passes bits (vector-length bits)))
