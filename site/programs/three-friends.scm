; Better Bound, three-friends: the problem's reference program.
; The problem's starting record is 206659 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #f:
;   (write (three-friends 3 (vector (vector 0 1) (vector 1 2))))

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

(define (mark pairs a marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (= (vector-ref pair 0) a)
            (vector-set! marked (vector-ref pair 1) #t))
        (mark pairs a marked (+ k 1)))))

(define (two? pairs marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (if (vector-ref marked (vector-ref pair 0))
                (vector-ref marked (vector-ref pair 1))
                #f)
            #t
            (two? pairs marked (+ k 1))))
      #f))

(define (look people pairs a found)
  (if (= a people)
      found
      (let* ((marked (make-vector people #f)))
        (mark pairs a marked 0)
        (look people pairs (+ a 1) (if (two? pairs marked 0) #t found)))))

(define (three-friends people pairs) (look people pairs 0 #f))
