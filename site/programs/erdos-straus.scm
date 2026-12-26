; Better Bound, erdos-straus: the problem's reference program.
; The problem's starting record is 5691991185979237 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(2 4 20):
;   (write (erdos-straus 5))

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

(define (divide n d count)
  (if (< n d) (if (= n 0) count 0) (divide (- n d) d (+ count 1))))

(define (find-b p q a b num den)
  (if (< q den)
      (vector)
      (let* ((c (if (< 0 den) (divide num den 0) 0)))
        (if (= c 0) (find-b p q a (+ b 1) (+ num q) (+ den p)) (vector a b c)))))

(define (find-a n a p q)
  (if (< n a)
      (vector)
      (let* ((answer (if (< 0 p) (find-b p q a 1 q (- p q)) (vector))))
        (if (= (vector-length answer) 0)
            (find-a n (+ a 1) (+ p 4) (+ q n))
            answer))))

(define (erdos-straus n) (find-a n 1 (- 4 n) n))
