; Better Bound, reach: the problem's reference program.
; The problem's starting record is 1380064 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (reach 3 (vector (vector 0 1) (vector 1 2))))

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

(define (follow roads seen k)
  (if (< k (vector-length roads))
      (let* ((road (vector-ref roads k)))
        (if (vector-ref seen (vector-ref road 0))
            (vector-set! seen (vector-ref road 1) #t))
        (follow roads seen (+ k 1)))))

(define (rounds roads seen left)
  (if (< 0 left) (begin (follow roads seen 0) (rounds roads seen (- left 1)))))

(define (reach towns roads)
  (let* ((seen (make-vector towns #f)))
    (vector-set! seen 0 #t)
    (rounds roads seen towns)
    (vector-ref seen (- towns 1))))
